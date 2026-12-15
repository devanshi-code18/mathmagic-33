// rtest.cpp: necessary-condition test for (V,W) pairs. R_n(x) = FH_n(x, Z)/n (first-hit weight of zero states within n
// steps, x not in Z; R=0 on Z). Prints G_k = (Kt^k R_n)(root) for k = 0..KMAX. If G_k grows without bound, no
// superharmonic W with lambda W >= R exists (W(root) >= Kt^k W(root)).
// usage: rtest s n KMAX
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
  double s=atof(argv[1]); int N=atoi(argv[2]), KM=atoi(argv[3]); int D=N+KM;
  double u=s*s*s/(s*s+1), d=1/(s*(s*s+1));
  vector<u64> keys; vector<int> dep; unordered_map<u64,int> id; array<int,6> z{}; keys.push_back(pack(z)); dep.push_back(0); id[keys[0]]=0;
  vector<array<int,2>> cid; vector<array<float,2>> cw; vector<char> isZ;
  for(size_t i=0;i<keys.size();i++){ array<int,6> sc=unpackk(keys[i]); int mn=min(sc[pidx[0][1]],min(sc[pidx[1][2]],sc[pidx[2][3]])); isZ.push_back(mn==0);
    if(dep[i]>=D){ cid.push_back({-1,-1}); cw.push_back({0,0}); continue; } array<int,6> c1,c2; children(sc,c1,c2); int s2=S2of(sc); array<int,2> ci; array<float,2> wi; int t=0;
    for(auto& c: {c1,c2}){ u64 k=pack(c); auto it=id.find(k); int j; if(it==id.end()){ j=keys.size(); id[k]=j; keys.push_back(k); dep.push_back(dep[i]+1);} else j=it->second; ci[t]=j; wi[t]=(S2of(c)==s2+1? u:d); t++; }
    cid.push_back(ci); cw.push_back(wi); }
  size_t n=keys.size(); fprintf(stderr,"states %zu\n",n);
  // FH_N: F(x) for dep(x) <= D-N... iterate: F_0 = 0 off Z; F_j(x) = sum_c w (Z(c) ? 1 : F_{j-1}(c)) for x not in Z
  vector<double> F(n,0.0), Fn(n,0.0);
  vector<double> Fm2(n,0.0), Fm1(n,0.0);
  for(int j=1;j<=N;j++){ for(size_t i=0;i<n;i++){ if(isZ[i]||dep[i]>D-j){ Fn[i]=0; continue; } double v=0; for(int t=0;t<2;t++){ int c=cid[i][t]; v+=cw[i][t]*(isZ[c]?1.0:F[c]); } Fn[i]=v; } Fm2=Fm1; Fm1=F; swap(F,Fn); }
  // R ~ (FH_N - FH_{N-2})/2 (removes the constant offset; parity-safe)
  for(size_t i=0;i<n;i++) F[i]=(F[i]-Fm2[i])/2;
  // G_k = Kt^k R (root): iterate backward: H_0 = R; H_j(x) = sum w H_{j-1}(c) for dep(x) <= KM - j
  vector<double> H=F, Hn(n);
  printf("k 0 G %.6g\n",H[0]);
  for(int k=1;k<=KM;k++){ for(size_t i=0;i<n;i++){ if(dep[i]>KM-k){ Hn[i]=0; continue; } Hn[i]=cw[i][0]*H[cid[i][0]]+cw[i][1]*H[cid[i][1]]; } swap(H,Hn); if(k%5==0) printf("k %d G %.6g\n",k,H[0]); }
}
