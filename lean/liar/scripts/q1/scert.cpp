// Certificate generator: n elements cannot be sorted in r comparisons.
// Entry = (poset up-array, depth r). For each pair (i<j) incomparable in the poset whose two
// children (closure of i<j, closure of j<i) both have count <= 2^(r-1), the entry names a refuted
// child: (side, entry index, perm) with relabel(child, perm) == entry.up and entry.r >= r-1.
// Children with count > 2^(r-1) need no witness. Output format (one entry per line):
//   r hex(up[0]),...,hex(up[n-1]) [i j side idx p0.p1....]*
// Orientation as LB: bit j of row i means i precedes j. Child side 0 = (i precedes j).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
static int n;
typedef array<uint16_t,16> UP;
static UP closureAdd(const UP& u, int a, int b){ // a precedes b
  UP v=u; uint16_t post = v[b] | (1<<b);
  for(int x=0;x<n;x++) if(x==a || (v[x]>>a&1)) v[x]|=post;
  return v;
}
static u64 countExt(const UP& u){
  int N=1<<n; static vector<u64> D; D.assign(N,0);
  uint16_t below[16]; for(int x=0;x<n;x++){below[x]=0; for(int i=0;i<n;i++) if(u[i]>>x&1) below[x]|=1<<i;}
  D[0]=1;
  for(int m=1;m<N;m++){ u64 s=0; for(int x=0;x<n;x++) if((m>>x&1) && !(below[x]&m)) s+=D[m^(1<<x)]; D[m]=s; }
  return D[N-1];
}
// colour refinement
static vector<u64> colours(const UP& u){
  vector<u64> col(n);
  for(int i=0;i<n;i++){ int a=__builtin_popcount(u[i]); int b=0; for(int j=0;j<n;j++) if(u[j]>>i&1) b++; col[i]=a*64+b; }
  for(int round=0;round<4;round++){
    vector<u64> nc(n);
    for(int i=0;i<n;i++){ vector<u64> ab,be; for(int j=0;j<n;j++){ if(u[i]>>j&1) ab.push_back(col[j]); if(u[j]>>i&1) be.push_back(col[j]); }
      sort(ab.begin(),ab.end()); sort(be.begin(),be.end()); u64 h=col[i]*1000003ULL; for(u64 x:ab) h=h*31+x; h^=0x9e3779b97f4a7c15ULL; for(u64 x:be) h=h*37+x; nc[i]=h; }
    col=nc;
  }
  return col;
}
static u64 invHash(const vector<u64>& col){ vector<u64> c=col; sort(c.begin(),c.end()); u64 h=1469598103934665603ULL; for(u64 x:c){h^=x; h*=1099511628211ULL;} return h; }
// find perm with relabel(a,perm)==b (perm[i] = image of i)
static bool isoSearch(const UP& a, const UP& b, const vector<u64>& ca, const vector<u64>& cb, vector<int>& perm){
  perm.assign(n,-1); vector<int> used(n,0);
  // order elements of a by colour class size
  vector<int> order(n); iota(order.begin(),order.end(),0);
  map<u64,int> csz; for(u64 x:ca) csz[x]++;
  sort(order.begin(),order.end(),[&](int x,int y){ return make_pair(csz[ca[x]],x) < make_pair(csz[ca[y]],y); });
  long steps=0;
  function<bool(int)> rec=[&](int k)->bool{
    if(++steps>2000000) return false;
    if(k==n) return true;
    int x=order[k];
    for(int y=0;y<n;y++){ if(used[y]||cb[y]!=ca[x]) continue;
      bool ok=true;
      for(int t=0;t<k&&ok;t++){ int z=order[t]; int w=perm[z];
        if(((a[x]>>z)&1)!=((b[y]>>w)&1)) ok=false; if(((a[z]>>x)&1)!=((b[w]>>y)&1)) ok=false; }
      if(!ok) continue;
      perm[x]=y; used[y]=1; if(rec(k+1)) return true; perm[x]=-1; used[y]=0; }
    return false;
  };
  return rec(0);
}
struct Wit { int i,j,side,idx; vector<int> perm; };
struct Entry { UP up; int r; vector<Wit> wits; vector<u64> col; };
static vector<Entry> cert;
static unordered_map<u64, vector<int>> byHash;     // refuted entries
static unordered_map<u64, vector<pair<UP,int>>> sortable; // known sortable (poset, r)
static long nodes=0;
static bool sameUP(const UP& a,const UP& b){ for(int i=0;i<n;i++) if(a[i]!=b[i]) return false; return true; }
// returns entry index if refuted at depth r, -1 if sortable; perm out maps u -> entry
static int refute(const UP& u, int r, vector<int>& permOut){
  u64 cnt=countExt(u);
  if(cnt<=1) return -1;
  vector<u64> col=colours(u); u64 h=invHash(col)^(u64)n*7919;
  // reuse refuted entry with r' >= r
  auto it=byHash.find(h);
  if(it!=byHash.end()) for(int k:it->second) if(cert[k].r>=r){ vector<int> p; if(isoSearch(u,cert[k].up,col,cert[k].col,p)){ permOut=p; return k; } }
  auto st=sortable.find(h);
  if(st!=sortable.end()) for(auto&[v,rr]:st->second) if(rr<=r){ vector<int> p; vector<u64> cv=colours(v); if(isoSearch(u,v,col,cv,p)) return -1; }
  if(cnt > (1ULL<<r)) { fprintf(stderr,"info-refuted node requested\n"); exit(2); }
  nodes++; if(nodes%1000==0) fprintf(stderr,"nodes %ld entries %zu\n",nodes,cert.size());
  u64 cap=1ULL<<(r-1);
  vector<tuple<u64,int,int,UP,UP,u64,u64>> qs;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
    if((u[i]>>j&1)||(u[j]>>i&1)) continue;
    UP c0=closureAdd(u,i,j), c1=closureAdd(u,j,i); u64 a=countExt(c0), b=countExt(c1);
    if(a>cap||b>cap) continue;
    qs.push_back({max(a,b),i,j,c0,c1,a,b});
  }
  sort(qs.begin(),qs.end(),[](auto&x,auto&y){return get<0>(x)<get<0>(y);});
  vector<Wit> wits;
  for(auto&[mx,i,j,c0,c1,a,b]:qs){
    int first = (a>=b)?0:1; // larger child first
    bool done=false;
    for(int s=0;s<2&&!done;s++){ int side = s==0?first:1-first; vector<int> p;
      int k=refute(side==0?c0:c1, r-1, p);
      if(k>=0){ wits.push_back({i,j,side,k,p}); done=true; }
    }
    if(!done){ sortable[h].push_back({u,r}); return -1; }
  }
  Entry e; e.up=u; e.r=r; e.wits=wits; e.col=col; cert.push_back(e); int idx=cert.size()-1;
  byHash[h].push_back(idx);
  permOut.assign(n,0); iota(permOut.begin(),permOut.end(),0);
  return idx;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int r=atoi(argv[2]); string out=argv[3];
  UP u{}; vector<int> p;
  int k=refute(u,r,p);
  if(k<0){ printf("SORTABLE: n=%d r=%d\n",n,r); return 1; }
  printf("refuted: n=%d r=%d entries=%zu nodes=%ld root=%d\n",n,r,cert.size(),nodes,k);
  // write root first: reorder so that root is line 0
  FILE* f=fopen(out.c_str(),"w");
  vector<int> order; order.push_back(k); for(int i=0;i<(int)cert.size();i++) if(i!=k) order.push_back(i);
  vector<int> pos(cert.size()); for(int i=0;i<(int)order.size();i++) pos[order[i]]=i;
  long nw=0;
  for(int ii:order){ Entry& e=cert[ii]; fprintf(f,"%d ",e.r);
    for(int i=0;i<n;i++) fprintf(f,"%s%x",i?",":"",e.up[i]);
    for(auto&w:e.wits){ fprintf(f," %d %d %d %d ",w.i,w.j,w.side,pos[w.idx]); for(int t=0;t<n;t++) fprintf(f,"%s%d",t?".":"",w.perm[t]); nw++; }
    fprintf(f,"\n"); }
  fclose(f);
  printf("witnesses=%ld\n",nw);
}
