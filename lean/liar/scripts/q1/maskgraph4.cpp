// Abstract mask graph for the all-e liar policy with board-tree zero phases.
// Positive mask = set of direct signs (pairs of positions, 0 = best) whose closure is total.
// Exit through cut c (rank j in hard-first priority by board depth): weight j-d, then the
// optimal board tree for the Ferrers board at c (cost = #queries) -> new total mask.
// Longest path from the initial Ford-Johnson leaves (label = #comparisons). Reports max label.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
static int K, D, L;
static int pid[16][16];
typedef vector<int> Shape;
struct Node { int i, j, yes, no; Shape mu; }; // leaf if i<0
struct ZT { vector<Node> nodes; int depth; };
static map<Shape, ZT> ztab;

static void subs(const Shape& lam, size_t i, int prev, Shape& cur, vector<Shape>& out){
  if(i==lam.size()){out.push_back(cur);return;}
  for(int v=0; v<=min(prev,lam[i]); v++){cur.push_back(v); subs(lam,i+1,v,cur,out); cur.pop_back();}
}
static map<vector<Shape>,pair<int,array<int,2>>> memo;
static int solve(const vector<Shape>& c, const Shape& lam){
  if(c.size()<=1) return 0;
  auto it=memo.find(c); if(it!=memo.end()) return it->second.first;
  int lower=0; while((1ul<<lower)<c.size()) lower++;
  int best=1000; array<int,2> bq={-1,-1};
  vector<tuple<size_t,int,int,int>> qs;
  for(size_t i=0;i<lam.size();i++) for(int j=0;j<lam[i];j++){ size_t na=0; for(auto&m:c) if(m[i]>j) na++; if(na==0||na==c.size()) continue; qs.push_back({max(na,c.size()-na),(int)(i+j),(int)i,j}); }
  sort(qs.begin(),qs.end());
  for(auto&[mx,s,i,j]:qs){ int lb=1; {int l=0; while((1ul<<l)<mx) l++; lb+=l;} if(lb>=best) continue;
    vector<Shape> A,B; for(auto&m:c) (m[i]>j?A:B).push_back(m);
    int v=1+max(solve(A,lam),solve(B,lam)); if(v<best){best=v; bq={i,j};} if(best==lower) break; }
  memo[c]={best,bq}; return best;
}
static int build(const vector<Shape>& c, const Shape& lam, vector<Node>& nodes){
  int id=nodes.size(); nodes.push_back(Node{-1,-1,-1,-1,{}});
  if(c.size()==1){ nodes[id].mu=c[0]; return id; }
  solve(c,lam); auto q=memo[c].second; int i=q[0], j=q[1];
  vector<Shape> A,B; for(auto&m:c) (m[i]>j?A:B).push_back(m);
  int y=build(A,lam,nodes); int n=build(B,lam,nodes);
  nodes[id].i=i; nodes[id].j=j; nodes[id].yes=y; nodes[id].no=n; return id;
}
static ZT& getZ(const Shape& lam){
  auto it=ztab.find(lam); if(it!=ztab.end()) return it->second;
  vector<Shape> c; Shape cur; subs(lam,0,1000,cur,c);
  ZT z; z.depth=solve(c,lam); build(c,lam,z.nodes);
  return ztab[lam]=z;
}
static Shape board(u64 m, int c){
  vector<int> best(c, K-c);
  for(int a=0;a<c;a++) for(int b=c;b<K;b++) if(!(a==c-1&&b==c) && (m>>pid[a][b]&1)){int ii=c-1-a; best[ii]=min(best[ii],b-c);}
  Shape lam; int r=K-c; for(int i=0;i<c;i++){r=min(r,best[i]); if(r==0) break; lam.push_back(r);} return lam;
}
// enumerate leaves: (new mask, cost)
static int Fof(u64 m){ vector<int> h; for(int c=1;c<K;c++) h.push_back(getZ(board(m,c)).depth); sort(h.rbegin(),h.rend()); int F=INT_MIN; for(int j=0;j<D;j++) F=max(F,h[j]+j-D); return F; }
static long locviol=0, loctot=0, necviol=0;
static void leaves(u64 m, int c, const ZT& z, vector<pair<u64,int>>& out){
  u64 base = m & ~(1ULL<<pid[c-1][c]);
  // DFS over tree, collecting queried cells
  vector<pair<int,int>> cells;
  function<void(int)> dfs=[&](int id){
    const Node& nd=z.nodes[id];
    if(nd.i<0){
      const Shape& mu=nd.mu;
      // new order: positions. upper u_i = c-1-i, lower v_j = c+j
      vector<int> order; int placed=0;
      for(int t=0;t<c;t++){ int i=c-1-t; int mm=max(placed,(int)(i<(int)mu.size()?mu[i]:0)); for(int j=placed;j<mm;j++) order.push_back(c+j); placed=mm; order.push_back(t); }
      for(int j=placed;j<K-c;j++) order.push_back(c+j);
      int np[16]; for(int x=0;x<K;x++) np[order[x]]=x;
      u64 nm=0;
      for(int a=0;a<K;a++) for(int b=a+1;b<K;b++) if(base>>pid[a][b]&1){int x=np[a],y=np[b]; nm|=1ULL<<pid[min(x,y)][max(x,y)];}
      for(auto&[a,b]:cells){int x=np[a],y=np[b]; nm|=1ULL<<pid[min(x,y)][max(x,y)];}
      out.push_back({nm,(int)cells.size()});
      return;
    }
    cells.push_back({c-1-nd.i, c+nd.j});
    dfs(nd.yes); dfs(nd.no);
    cells.pop_back();
  };
  dfs(0);
}
struct Pr{int rank; long games=0; bool better(int x,int y){games++; return false;}};
static vector<int> fj(const vector<int>& xs, const int* rank, vector<pair<int,int>>& lg){
  int n=xs.size(); if(n<=1) return xs;
  auto better=[&](int x,int y){ lg.push_back({x,y}); return rank[x]<rank[y]; };
  vector<pair<int,int>> prs;
  for(int i=0;i+1<n;i+=2){int a=xs[i],b=xs[i+1]; if(better(a,b)) prs.push_back({a,b}); else prs.push_back({b,a});}
  int strag=(n%2)?xs[n-1]:-1;
  vector<int> bigs; map<int,int> partner; for(auto&p:prs){bigs.push_back(p.first); partner[p.first]=p.second;}
  vector<int> sb=fj(bigs,rank,lg); vector<int> asc(sb.rbegin(),sb.rend());
  vector<int> pend,bound; for(int b:asc){pend.push_back(partner[b]); bound.push_back(b);} if(strag>=0){pend.push_back(strag); bound.push_back(-1);}
  vector<int> chain=sb; chain.push_back(pend[0]); int m=pend.size();
  vector<long> t={1,3}; while(t.back()<m) t.push_back(t.back()+2*t[t.size()-2]);
  long prev=1;
  for(size_t k=1;k<t.size();k++){ long hi=min<long>(t[k],m);
    for(long i=hi;i>prev;i--){ int x=pend[i-1],bd=bound[i-1]; int lo=0; if(bd>=0) lo=find(chain.begin(),chain.end(),bd)-chain.begin()+1; int h2=chain.size();
      while(lo<h2){int mid=(lo+h2)/2; if(better(x,chain[mid])) h2=mid; else lo=mid+1;}
      chain.insert(chain.begin()+lo,x);}
    prev=hi; if(hi==m) break;}
  return chain;
}

struct OTable {
  vector<u64> keys; vector<int16_t> vals; size_t n=0, mask=0;
  void init(size_t cap){ size_t c=16; while(c<cap*2) c<<=1; keys.assign(c,0); vals.assign(c,0); mask=c-1; n=0; }
  OTable(){ init(16); }
  size_t slot(u64 k) const { u64 h=k*0x9E3779B97F4A7C15ULL; h^=h>>29; size_t i=h&mask; while(keys[i]!=0 && keys[i]!=k) i=(i+1)&mask; return i; }
  void grow(){ vector<u64> ok; vector<int16_t> ov; ok.swap(keys); ov.swap(vals); size_t c=(mask+1)*2; keys.assign(c,0); vals.assign(c,0); mask=c-1; n=0;
    for(size_t i=0;i<ok.size();i++) if(ok[i]){ size_t j=slot(ok[i]); keys[j]=ok[i]; vals[j]=ov[i]; n++; } }
  int16_t* find(u64 k){ size_t i=slot(k); return keys[i]==k? &vals[i] : nullptr; }
  void put(u64 k,int16_t v){ if((n+1)*10>(mask+1)*7) grow(); size_t i=slot(k); if(keys[i]==0){keys[i]=k; n++;} vals[i]=v; }
  void clear(){ vector<u64>().swap(keys); vector<int16_t>().swap(vals); n=0; mask=0; }
};
int main(int argc,char**argv){
  K=atoi(argv[1]); D=K-1; L=K*(K-1)/2; int idx=0;
  for(int a=0;a<K;a++) for(int b=a+1;b<K;b++) pid[a][b]=idx++;
  unordered_map<u64,int> label; label.reserve(1<<20);
  vector<int> base(K); iota(base.begin(),base.end(),0);
  vector<int> p=base; int S=0;
  do { vector<pair<int,int>> lg; vector<int> ord=fj(base,p.data(),lg); int ell=lg.size(); S=max(S,ell);
       int pos[16]; for(int i=0;i<K;i++) pos[ord[i]]=i; u64 m=0; for(auto&[x,y]:lg){int a=pos[x],b=pos[y]; m|=1ULL<<pid[min(a,b)][max(a,b)];}
       auto it=label.find(m); if(it==label.end()||it->second<ell) label[m]=ell;
  } while(next_permutation(p.begin(),p.end()));
  printf("K=%d S=%d initial masks=%zu\n",K,S,label.size()); fflush(stdout);
  // layered longest path with per-layer maps (edges never go to lower layers)
  vector<OTable> lab(L+1);
  const int16_t SET=16384; // settled flag added to labels (labels are small)
  const int16_t OFF=8192;  // labels stored with offset to stay positive
  for(auto&[m,g]:label) lab[__builtin_popcountll(m)].put(m,(int16_t)(g+OFF));
  { unordered_map<u64,int>().swap(label); }
  long edges=0; int gmax=INT_MIN; size_t peak=0;
  for(int sz=0; sz<=L; sz++){
    auto& cur=lab[sz];
    priority_queue<pair<int,u64>> pq; for(size_t i=0;i<cur.keys.size();i++) if(cur.keys[i]) pq.push({cur.vals[i]-OFF,cur.keys[i]});
    long cnt=0;
    while(!pq.empty()){
      auto [g,m]=pq.top(); pq.pop();
      int16_t* pv=cur.find(m);
      if((*pv&SET) || *pv-OFF!=g) continue;
      *pv|=SET; cnt++; gmax=max(gmax,g);
      int FP=Fof(m); if(g+FP>S) necviol++;
      vector<pair<int,int>> cuts; vector<Shape> shp(K);
      for(int c=1;c<K;c++){ shp[c]=board(m,c); cuts.push_back({-getZ(shp[c]).depth,c}); }
      sort(cuts.begin(),cuts.end());
      for(int j=0;j<D;j++){ int c=cuts[j].second; ZT& z=getZ(shp[c]);
        vector<pair<u64,int>> out; leaves(m,c,z,out);
        for(auto&[nm,cost]:out){ int w=j-D+cost; int ng=g+w; edges++;
          loctot++; if(Fof(nm) > FP + D - j - cost) locviol++;
          int nsz=__builtin_popcountll(nm);
          if(nsz<sz || (nsz==sz && w>0)) { fprintf(stderr,"cycle risk\n"); return 1; }
          auto& tgt=lab[nsz];
          int16_t* q=tgt.find(nm);
          if(!q){ tgt.put(nm,(int16_t)(ng+OFF)); if(nsz==sz) pq.push({ng,nm}); }
          else { int16_t old=*q; if(old&SET){ if((old&~SET)-OFF<ng){fprintf(stderr,"positive cycle\n"); return 1;} }
                 else if(old-OFF<ng){ *q=(int16_t)(ng+OFF); if(nsz==sz) pq.push({ng,nm}); } }
        }
      }
    }
    size_t live=0; for(int t=sz;t<=L;t++) live+=lab[t].n; peak=max(peak,live);
    if(cnt) { printf("layer %d: settled %ld, live masks %zu, max label so far %d\n",sz,cnt,live,gmax); fflush(stdout); }
    lab[sz].clear();
  }
  printf("local invariant violations %ld / %ld; necessary-condition violations %ld\n",locviol,loctot,necviol);
  printf("K=%d: S=%d max label=%d peak live masks=%zu edges=%ld shapes=%zu => %s\n",K,S,gmax,peak,edges,ztab.size(), gmax<=S?"policy proves K e + S":"policy FAILS");
}
