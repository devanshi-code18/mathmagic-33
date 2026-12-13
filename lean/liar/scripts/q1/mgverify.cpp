// Independent second implementation of the board-tree all-e certificate graph (Q1).
// Differences from maskgraph3.cpp: masks indexed by (p,q) -> p*K+q bits in a 128-bit word;
// free cells computed from the transitive closure (Warshall) of the mask minus the cut pair;
// extension sets represented as explicit orders (interleavings checked against the closure);
// optimal zero trees by minimax over pair queries on extension sets, tie rule
// (largest side, distance from the cut, upper distance) = the board-cell rule of maskgraph3;
// leaves give the new order directly. Longest path layered by mask size.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 M;
static int K, D;
static inline M bit(int p,int q){ return (M)1 << (p*K+q); }       // p<q, p above q
static inline bool has(M m,int p,int q){ return (m>>(p*K+q))&1; }
static int popc(M m){ return __builtin_popcountll((unsigned long long)m)+__builtin_popcountll((unsigned long long)(m>>64)); }
struct H { size_t operator()(const M& m) const { unsigned long long a=(unsigned long long)m, b=(unsigned long long)(m>>64); return a*0x9E3779B97F4A7C15ULL ^ (b+0x632BE59BD9B4E019ULL)*0xC2B2AE3D27D4EB4FULL; } };

// closure of a mask (positions 0..K-1, relation "p above q" for p<q) minus the pair (c-1,c)
static void closureRows(M m, int c, uint16_t* below){ // below[p] = set of q that p is above
  for(int p=0;p<K;p++){ below[p]=0; for(int q=p+1;q<K;q++) if(has(m,p,q) && !(p==c-1&&q==c)) below[p]|=1<<q; }
  for(int k=0;k<K;k++) for(int p=0;p<K;p++) if(below[p]>>k&1) below[p]|=below[k];
}
typedef vector<int> Ord; // order as list of old positions, best first
struct ZNode { int a,b; int yes,no; int leaf; }; // query: is a above b ?
struct ZTree { vector<ZNode> nodes; vector<Ord> leaves; int depth; };
static map<vector<Ord>, pair<int,pair<int,int>>> memo;
static int cutC; // current cut for tie rule
static int dist(int a,int b){ int u = min(a,b), v=max(a,b); return (cutC-1-u)+(v-cutC); }
static int solve(const vector<Ord>& E){
  if(E.size()<=1) return 0;
  auto it=memo.find(E); if(it!=memo.end()) return it->second.first;
  int lower=0; while((1ul<<lower)<E.size()) lower++;
  vector<array<int,4>> qs; // (maxside, dist, upperdist, idx) with a above-candidate
  vector<pair<int,int>> prs;
  for(int a=0;a<K;a++) for(int b=a+1;b<K;b++){
    size_t na=0; for(auto& o:E){ int pa=find(o.begin(),o.end(),a)-o.begin(), pb=find(o.begin(),o.end(),b)-o.begin(); if(pa<pb) na++; }
    if(na==0||na==E.size()) continue;
    // in board terms: upper element u (a < cut) and lower v; cell (i,j) = (c-1-a, b-c)
    qs.push_back({(int)max(na,E.size()-na), dist(a,b), cutC-1-a, (int)prs.size()}); prs.push_back({a,b});
  }
  sort(qs.begin(),qs.end());
  int best=1000; pair<int,int> bq{-1,-1};
  for(auto& q:qs){ int mx=q[0]; int lb=1; {int l=0; while((1<<l)<mx) l++; lb+=l;} if(lb>=best) continue;
    int a=prs[q[3]].first, b=prs[q[3]].second; vector<Ord> A,B;
    for(auto& o:E){ int pa=find(o.begin(),o.end(),a)-o.begin(), pb=find(o.begin(),o.end(),b)-o.begin(); (pa<pb?A:B).push_back(o); }
    int v=1+max(solve(A),solve(B)); if(v<best){best=v; bq={a,b};} if(best==lower) break; }
  memo[E]={best,bq}; return best;
}
static int build(const vector<Ord>& E, ZTree& z){
  int id=z.nodes.size(); z.nodes.push_back({-1,-1,-1,-1,-1});
  if(E.size()==1){ z.nodes[id].leaf=z.leaves.size(); z.leaves.push_back(E[0]); return id; }
  solve(E); auto q=memo[E].second; int a=q.first,b=q.second; vector<Ord> A,B;
  for(auto& o:E){ int pa=find(o.begin(),o.end(),a)-o.begin(), pb=find(o.begin(),o.end(),b)-o.begin(); (pa<pb?A:B).push_back(o); }
  int y=build(A,z), n=build(B,z); z.nodes[id].a=a; z.nodes[id].b=b; z.nodes[id].yes=y; z.nodes[id].no=n; return id;
}
// extension set of mask minus cut c: interleavings of upper chain [0..c-1] and lower [c..K-1]
static vector<Ord> exts(M m, int c){
  uint16_t below[16]; closureRows(m,c,below);
  vector<Ord> E;
  // interleavings: choose positions for upper elements
  vector<int> sel(K,0); fill(sel.begin(), sel.begin()+c, 1); sort(sel.begin(),sel.end(),greater<int>());
  do { Ord o; int u=0,l=c; for(int t=0;t<K;t++) o.push_back(sel[t]?u++:l++);
       // consistent: for p<q with p above q in closure, p must precede q in o
       int pos[16]; for(int t=0;t<K;t++) pos[o[t]]=t; bool ok=true;
       for(int p=0;p<K&&ok;p++) for(int q=0;q<K&&ok;q++) if(below[p]>>q&1) if(pos[p]>pos[q]) ok=false;
       if(ok) E.push_back(o);
  } while(prev_permutation(sel.begin(),sel.end()));
  sort(E.begin(),E.end());
  return E;
}
static map<pair<int,vector<int>>, ZTree> zcache;
// free-cell signature from the closure: for each upper element (distance i from the cut) the
// number of lower elements whose relation to it is not implied
static vector<int> freeSig(M m,int c){
  uint16_t below[16]; closureRows(m,c,below);
  vector<int> sig;
  for(int i=0;i<c;i++){ int u=c-1-i; int cntf=0; for(int v=c;v<K;v++) if(!(below[u]>>v&1)) cntf++; sig.push_back(cntf); }
  return sig;
}
static ZTree& zfor(M m,int c){
  auto key=make_pair(c,freeSig(m,c));
  auto it=zcache.find(key); if(it!=zcache.end()) return it->second;
  vector<Ord> E=exts(m,c);
  cutC=c; ZTree z; z.depth=solve(E); build(E,z);
  return zcache[key]=z;
}
static void leavesOf(M m,int c,ZTree& z, vector<pair<M,int>>& out){
  M base = m & ~bit(c-1,c);
  vector<pair<int,int>> asked;
  function<void(int)> dfs=[&](int id){
    ZNode& nd=z.nodes[id];
    if(nd.leaf>=0){ const Ord& o=z.leaves[nd.leaf]; int np[16]; for(int t=0;t<K;t++) np[o[t]]=t;
      M nm=0; for(int p=0;p<K;p++) for(int q=p+1;q<K;q++) if(has(base,p,q)){int x=np[p],y=np[q]; nm|=bit(min(x,y),max(x,y));}
      for(auto&[a,b]:asked){int x=np[a],y=np[b]; nm|=bit(min(x,y),max(x,y));}
      out.push_back({nm,(int)asked.size()}); return; }
    asked.push_back({nd.a,nd.b}); dfs(nd.yes); dfs(nd.no); asked.pop_back();
  };
  dfs(0);
}
// Ford-Johnson (best first) written independently
static vector<int> merge_ins(vector<int> xs, const vector<int>& rank, vector<pair<int,int>>& log){
  int n=xs.size(); if(n<=1) return xs;
  auto beats=[&](int x,int y){ log.push_back({x,y}); return rank[x]<rank[y]; };
  vector<int> winners, losers;
  for(int i=0;i+1<n;i+=2){ int a=xs[i], b=xs[i+1]; if(beats(a,b)){winners.push_back(a); losers.push_back(b);} else {winners.push_back(b); losers.push_back(a);} }
  vector<int> sw=merge_ins(winners,rank,log); // best first
  vector<int> part(K,-1); for(size_t i=0;i<winners.size();i++) part[winners[i]]=losers[i];
  vector<int> pend, lim; for(int t=(int)sw.size()-1;t>=0;t--){ pend.push_back(part[sw[t]]); lim.push_back(sw[t]); }
  if(n%2){ pend.push_back(xs[n-1]); lim.push_back(-1); }
  vector<int> chain=sw; chain.push_back(pend[0]);
  int m=pend.size(); vector<int> J={1,3}; while(J.back()<m) J.push_back(J.back()+2*J[J.size()-2]);
  int prev=1;
  for(size_t k=1;k<J.size();k++){ int hi=min(J[k],m);
    for(int i=hi;i>prev;i--){ int x=pend[i-1]; int lo=0; if(lim[i-1]>=0) lo=find(chain.begin(),chain.end(),lim[i-1])-chain.begin()+1; int up=chain.size();
      while(lo<up){ int md=(lo+up)/2; if(beats(x,chain[md])) up=md; else lo=md+1; } chain.insert(chain.begin()+lo,x); }
    prev=hi; if(hi==m) break; }
  return chain;
}
struct Tab { unordered_map<M,int,H> mp; };
int main(int argc,char**argv){
  K=atoi(argv[1]); D=K-1;
  vector<Tab> lab(K*K);
  int S=0; long nleaf=0;
  vector<int> players(K); iota(players.begin(),players.end(),0);
  vector<int> rank(K); iota(rank.begin(),rank.end(),0);
  do { vector<pair<int,int>> log; vector<int> ord=merge_ins(players, rank, log);
       int ell=log.size(); S=max(S,ell); nleaf++;
       int pos[16]; for(int t=0;t<K;t++) pos[ord[t]]=t;
       M m=0; for(auto&[x,y]:log){int a=pos[x],b=pos[y]; m|=bit(min(a,b),max(a,b));}
       auto& t=lab[popc(m)].mp; auto it=t.find(m); if(it==t.end()||it->second<ell) t[m]=ell;
  } while(next_permutation(rank.begin(),rank.end()));
  printf("K=%d S=%d leaves=%ld\n",K,S,nleaf); fflush(stdout);
  int gmax=INT_MIN; long edges=0; size_t total=0;
  for(int sz=0; sz<K*K; sz++){
    auto& cur=lab[sz].mp; if(cur.empty()) continue;
    priority_queue<pair<int,M>> pq; for(auto&[m,g]:cur) pq.push({g,m});
    const int DONE=1<<20; long cnt=0;
    while(!pq.empty()){
      auto [g,m]=pq.top(); pq.pop(); int& cv=cur[m]; if(cv>=DONE/2 || cv!=g) continue; cv=g+DONE; cnt++; gmax=max(gmax,g);
      vector<pair<int,int>> cuts; for(int c=1;c<K;c++) cuts.push_back({-zfor(m,c).depth,c});
      sort(cuts.begin(),cuts.end());
      for(int j=0;j<D;j++){ int c=cuts[j].second; ZTree& z=zfor(m,c); vector<pair<M,int>> out; leavesOf(m,c,z,out);
        for(auto&[nm,cost]:out){ int ng=g+j-D+cost; edges++; int nsz=popc(nm);
          if(nsz<sz || (nsz==sz && j-D+cost>0)){ puts("ORDER VIOLATION"); return 1; }
          auto& tg=lab[nsz].mp; auto it=tg.find(nm);
          if(it==tg.end()){ tg[nm]=ng; if(nsz==sz) pq.push({ng,nm}); }
          else if(it->second>=DONE/2){ if(it->second-DONE<ng){ puts("POSITIVE CYCLE"); return 1; } }
          else if(it->second<ng){ it->second=ng; if(nsz==sz) pq.push({ng,nm}); } } }
    }
    total+=cnt; printf("size %d: %ld masks, max label %d\n",sz,cnt,gmax); fflush(stdout);
    unordered_map<M,int,H>().swap(cur);
  }
  printf("K=%d independent: S=%d max label=%d masks=%zu edges=%ld zero-trees=%zu => %s\n",K,S,gmax,total,edges,zcache.size(), gmax<=S?"OK":"FAIL");
}
