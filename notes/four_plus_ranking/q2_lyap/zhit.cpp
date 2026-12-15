// bfrom.cpp: B_n(x0) = Kt^n 1 (x0) for a given start state x0 on the K=4 LE runner-up chain (pi-relative scores).
// usage: bfrom s D a01 a02 a03 a12 a13 a23   (score order (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)); prints B_n for n=1..D
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
const int K=4, NP=6; int pidx[4][4]; vector<array<int,2>> prs; vector<array<int,6>> sgn;
static inline u64 pack(const array<int,6>& sc){ u64 k=0; for(int e=0;e<NP;e++) k=(k<<10)|(u64)sc[e]; return k; }
static inline array<int,6> unpackk(u64 k){ array<int,6> sc; for(int e=NP-1;e>=0;e--){ sc[e]=k&1023; k>>=10; } return sc; }
int S2of(const array<int,6>& sc){ int S[24]; for(int s=0;s<24;s++){ int v=0; for(int e=0;e<NP;e++) v+=sgn[s][e]*sc[e]; S[s]=v; } sort(S,S+24,greater<int>()); return S[1]; }
int playedPair(const array<int,6>& sc){ int bk=-1,m=INT_MAX; for(int k=0;k<K-1;k++){ int v=sc[pidx[k][k+1]]; if(v<m){m=v;bk=k;} } return bk; }
void children(const array<int,6>& sc, array<int,6>& c1, array<int,6>& c2){
  int bk=playedPair(sc); int e=pidx[bk][bk+1]; c1=sc; c1[e]++;
  if(sc[e]>=1){ c2=sc; c2[e]--; }
  else { int perm[4]={0,1,2,3}; swap(perm[bk],perm[bk+1]); array<int,6> d{};
    for(int i=0;i<K;i++) for(int j=i+1;j<K;j++){ if(i==bk&&j==bk+1) continue; int ni=perm[i],nj=perm[j]; int a=min(ni,nj),b=max(ni,nj); d[pidx[a][b]]=sc[pidx[i][j]]; }
    d[e]=1; c2=d; } }
int main(int argc,char**argv){
  int NPx=0; for(int i=0;i<K;i++) for(int j=i+1;j<K;j++){ pidx[i][j]=pidx[j][i]=NPx++; prs.push_back({i,j}); }
  int perm[4]={0,1,2,3}; do { int pos[4]; for(int k=0;k<K;k++) pos[perm[k]]=k; array<int,6> sv; for(int e=0;e<NP;e++) sv[e]= pos[prs[e][0]]<pos[prs[e][1]]?1:-1; sgn.push_back(sv);} while(next_permutation(perm,perm+4));
  double s=atof(argv[1]); int D=atoi(argv[2]); array<int,6> x0; for(int e=0;e<6;e++) x0[e]=atoi(argv[3+e]);
  double u=s*s*s/(s*s+1), d=1/(s*(s*s+1));
  vector<u64> keys; vector<int> dep; unordered_map<u64,int> id; keys.push_back(pack(x0)); dep.push_back(0); id[keys[0]]=0;
  vector<array<int,2>> cid; vector<array<double,2>> cw;
  for(size_t i=0;i<keys.size();i++){ if(dep[i]>=D){ cid.push_back({-1,-1}); cw.push_back({0,0}); continue; } array<int,6> sc=unpackk(keys[i]),c1,c2; children(sc,c1,c2); int s2=S2of(sc); array<int,2> ci; array<double,2> wi; int t=0;
    for(auto& c: {c1,c2}){ u64 k=pack(c); auto it=id.find(k); int j; if(it==id.end()){ j=keys.size(); id[k]=j; keys.push_back(k); dep.push_back(dep[i]+1);} else j=it->second; ci[t]=j; wi[t]=(S2of(c)==s2+1? u:d); t++; }
    cid.push_back(ci); cw.push_back(wi); }
  size_t n=keys.size(); fprintf(stderr,"states %zu\n",n);
  // B_k(x) for x with dep(x) <= D-k; iterate
  vector<double> B(n,0.0), Bn(n); for(size_t i=1;i<n;i++){ auto sc=unpackk(keys[i]); int mn=min(sc[pidx[0][1]],min(sc[pidx[1][2]],sc[pidx[2][3]])); if(mn==0) B[i]=1; }
  for(int k=1;k<=D;k++){ for(size_t i=0;i<n;i++){ if(dep[i]>D-k){ Bn[i]=0; continue; } { auto sc=unpackk(keys[i]); int mn=min(sc[pidx[0][1]],min(sc[pidx[1][2]],sc[pidx[2][3]])); if(mn==0 && i!=0){ Bn[i]=1; } else Bn[i]=cw[i][0]*B[cid[i][0]]+cw[i][1]*B[cid[i][1]]; } } swap(B,Bn); if(k%5==0) printf("%d %.10g\n",k,B[0]); }
}
