// LE min-adjacent-margin rule, pi-relative "runner-up" chain for K players (truth-free, Bayes).
// A_n(x) = sum over n-step paths of prod (p if S2 up else q); error_Bayes in [A/K!, (K!-1)A/K!].
// Computes B_n(x) = A_n(x)/F^n on all states reachable from root within depth D (states at depth <= D-n),
// prints B_n(root) and, for states listed in stdin? (no) -- prints diffs at root and for depth<=dprint states.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int K, NP; int pidx[8][8]; vector<array<int,2>> prs; vector<vector<int>> sgn; // sgn[sigma][pair]
static inline u64 pack(const vector<int>& sc){ u64 k=0; for(int e=0;e<NP;e++) k=(k<<8)|(u64)sc[e]; return k; }
static inline void unpack(u64 k, vector<int>& sc){ for(int e=NP-1;e>=0;e--){ sc[e]=k&255; k>>=8; } }
int S2of(const vector<int>& sc){ int m1=INT_MIN,m2=INT_MIN; for(auto& sv: sgn){ int s=0; for(int e=0;e<NP;e++) s+=sv[e]*sc[e]; if(s>m1){m2=m1;m1=s;} else if(s>m2) m2=s; } return m2; }
void children(const vector<int>& sc, vector<vector<int>>& out){
  out.clear(); int bk=-1,m=INT_MAX; for(int k=0;k<K-1;k++){ int v=sc[pidx[k][k+1]]; if(v<m){m=v;bk=k;} }
  int e=pidx[bk][bk+1];
  vector<int> c=sc; c[e]++; out.push_back(c);
  if(sc[e]>=1){ c=sc; c[e]--; out.push_back(c); }
  else { vector<int> perm(K); iota(perm.begin(),perm.end(),0); swap(perm[bk],perm[bk+1]);
    vector<int> d(NP,0); for(int i=0;i<K;i++) for(int j=i+1;j<K;j++){ if(i==bk&&j==bk+1) continue; int ni=perm[i],nj=perm[j]; int a=min(ni,nj),b=max(ni,nj); d[pidx[a][b]]=sc[pidx[i][j]]; }
    d[e]=1; out.push_back(d); }
}
int main(int argc,char**argv){
  K=atoi(argv[1]); double p=atof(argv[2]); int D=atoi(argv[3]); int dprint=atoi(argv[4]);
  double q=1-p, a=1.0/K, F=pow(p,1-a)*pow(q,a)+pow(q,1-a)*pow(p,a);
  NP=0; for(int i=0;i<K;i++) for(int j=i+1;j<K;j++){ pidx[i][j]=pidx[j][i]=NP++; prs.push_back({i,j}); }
  vector<int> perm(K); iota(perm.begin(),perm.end(),0);
  do { vector<int> pos(K); for(int k=0;k<K;k++) pos[perm[k]]=k; vector<int> sv(NP); for(int e=0;e<NP;e++) sv[e]= pos[prs[e][0]]<pos[prs[e][1]]?1:-1; sgn.push_back(sv);} while(next_permutation(perm.begin(),perm.end()));
  // BFS depths
  unordered_map<u64,int> depth; vector<vector<u64>> lev(D+1);
  vector<int> z(NP,0); u64 r=pack(z); depth[r]=0; lev[0].push_back(r);
  vector<vector<int>> ch; vector<int> sc(NP);
  for(int d=0; d<D; d++) for(u64 x: lev[d]){ unpack(x,sc); children(sc,ch); for(auto& c: ch){ u64 k=pack(c); if(!depth.count(k)){ depth[k]=d+1; lev[d+1].push_back(k);} } }
  size_t tot=depth.size(); fprintf(stderr,"states %zu\n",tot);
  // index
  vector<u64> keys; keys.reserve(tot); for(int d=0;d<=D;d++) for(u64 x: lev[d]) keys.push_back(x);
  unordered_map<u64,int> id; for(size_t i=0;i<keys.size();i++) id[keys[i]]=i;
  vector<int> dep(keys.size()); for(size_t i=0;i<keys.size();i++) dep[i]=depth[keys[i]];
  // transitions
  vector<array<int,2>> cid(keys.size(),{-1,-1}); vector<array<double,2>> cw(keys.size());
  for(size_t i=0;i<keys.size();i++){ if(dep[i]>=D) continue; unpack(keys[i],sc); int s2=S2of(sc); children(sc,ch);
    for(int j=0;j<2;j++){ u64 k=pack(ch[j]); cid[i][j]=id[k]; int s2c=S2of(ch[j]); cw[i][j]=(s2c==s2+1? p:q)/F; } }
  vector<double> B(keys.size(),1.0), Bn(keys.size());
  vector<double> prevroot;
  for(int n=1;n<=D;n++){
    for(size_t i=0;i<keys.size();i++){ if(dep[i]>D-n){ Bn[i]=0; continue;} Bn[i]=cw[i][0]*B[cid[i][0]]+cw[i][1]*B[cid[i][1]]; }
    swap(B,Bn);
    if(n%10==0) printf("n %d B(root) %.10g\n",n,B[0]);
  }
  // print diffs for low-depth states: B_D-d(x) values not aligned; skip
  return 0;
}
