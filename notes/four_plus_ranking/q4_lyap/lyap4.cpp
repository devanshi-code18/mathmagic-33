// lyap4.cpp - K = 4 LE runner-up chain (pi-relative scores, min adjacent pair played, leftmost on ties).
// Weights: p if S_2 goes up, else q; kernel normalized by F = p^{3/4}q^{1/4} + q^{3/4}p^{1/4}.
// Modes:
//   lyap4 count D                     : reachable states per depth
//   lyap4 asym p D n dmax             : B_n = Kt^n 1 on states of depth <= dmax (needs dmax + n <= D); prints
//                                       per state: depth, 6 scores, B_n, B_n - B_{n-1}
//   lyap4 check p D cand c v0 [params]: checks Kt W <= W, Kt V <= V + c W, V >= v0 on states of depth < D for candidate
//                                       `cand`; prints first violating depth and worst ratios.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
const int K = 4, NP = 6;
int pidx[4][4]; vector<array<int,2>> prs; vector<array<int,6>> sgn;
static inline u64 pack(const array<int,6>& sc){ u64 k=0; for(int e=0;e<NP;e++) k=(k<<10)|(u64)sc[e]; return k; }
static inline array<int,6> unpackk(u64 k){ array<int,6> sc; for(int e=NP-1;e>=0;e--){ sc[e]=k&1023; k>>=10; } return sc; }
void sortedS(const array<int,6>& sc, int* S){ for(int s=0;s<24;s++){ int v=0; for(int e=0;e<NP;e++) v+=sgn[s][e]*sc[e]; S[s]=v; } sort(S,S+24,greater<int>()); }
int S2of(const array<int,6>& sc){ int S[24]; sortedS(sc,S); return S[1]; }
int playedPair(const array<int,6>& sc){ int bk=-1,m=INT_MAX; for(int k=0;k<K-1;k++){ int v=sc[pidx[k][k+1]]; if(v<m){m=v;bk=k;} } return bk; }
void children(const array<int,6>& sc, array<int,6>& c1, array<int,6>& c2){
  int bk=playedPair(sc); int e=pidx[bk][bk+1];
  c1=sc; c1[e]++;
  if(sc[e]>=1){ c2=sc; c2[e]--; }
  else { int perm[4]={0,1,2,3}; swap(perm[bk],perm[bk+1]); array<int,6> d{};
    for(int i=0;i<K;i++) for(int j=i+1;j<K;j++){ if(i==bk&&j==bk+1) continue; int ni=perm[i],nj=perm[j]; int a=min(ni,nj),b=max(ni,nj); d[pidx[a][b]]=sc[pidx[i][j]]; }
    d[e]=1; c2=d; }
}
struct Chain {
  vector<u64> keys; vector<int> dep; vector<array<int,2>> cid; vector<array<double,2>> cw; vector<array<int,6>> st;
  void build(double p, int D){
    double q=1-p, F=pow(p,0.75)*pow(q,0.25)+pow(q,0.75)*pow(p,0.25);
    unordered_map<u64,int> id; array<int,6> z{}; keys.push_back(pack(z)); dep.push_back(0); id[keys[0]]=0;
    for(size_t i=0;i<keys.size();i++){ if(dep[i]>=D) continue; array<int,6> sc=unpackk(keys[i]), c1, c2; children(sc,c1,c2);
      for(auto& c: {c1,c2}){ u64 k=pack(c); if(!id.count(k)){ id[k]=keys.size(); keys.push_back(k); dep.push_back(dep[i]+1);} } }
    size_t n=keys.size(); cid.assign(n,{-1,-1}); cw.assign(n,{0,0}); st.resize(n);
    for(size_t i=0;i<n;i++){ st[i]=unpackk(keys[i]); if(dep[i]>=D) continue; array<int,6> c1,c2; children(st[i],c1,c2); int s2=S2of(st[i]);
      cid[i][0]=id[pack(c1)]; cid[i][1]=id[pack(c2)]; cw[i][0]=(S2of(c1)==s2+1? p:q)/F; cw[i][1]=(S2of(c2)==s2+1? p:q)/F; }
  }
};
// ---------------- candidate (V, W) programs ----------------
// features of a state: adjacent scores a01, a12, a23; nonadjacent b02, b13, b03; sorted S-values
struct Feat { int a[3], b[3], S[24], m, srt[3]; };
Feat feat(const array<int,6>& sc){ Feat f; f.a[0]=sc[pidx[0][1]]; f.a[1]=sc[pidx[1][2]]; f.a[2]=sc[pidx[2][3]]; f.b[0]=sc[pidx[0][2]]; f.b[1]=sc[pidx[1][3]]; f.b[2]=sc[pidx[0][3]];
  sortedS(sc,f.S); f.m=min(f.a[0],min(f.a[1],f.a[2])); f.srt[0]=f.a[0]; f.srt[1]=f.a[1]; f.srt[2]=f.a[2]; sort(f.srt,f.srt+3); return f; }
vector<double> PR; double sG;  // params, s = rho^{1/4}
#include "lyap4_cands.inc"
int main(int argc,char**argv){
  int NPx=0; for(int i=0;i<K;i++) for(int j=i+1;j<K;j++){ pidx[i][j]=pidx[j][i]=NPx++; prs.push_back({i,j}); }
  int perm[4]={0,1,2,3}; do { int pos[4]; for(int k=0;k<K;k++) pos[perm[k]]=k; array<int,6> sv; for(int e=0;e<NP;e++) sv[e]= pos[prs[e][0]]<pos[prs[e][1]]?1:-1; sgn.push_back(sv);} while(next_permutation(perm,perm+4));
  string mode=argv[1];
  if(mode=="count"){ int D=atoi(argv[2]); Chain C; C.build(0.75,D); vector<long> cnt(D+1); for(int d: C.dep) cnt[d]++; long tot=0; for(int d=0;d<=D;d++){ tot+=cnt[d]; if(d%10==0||d==D) printf("depth %d: %ld (cum %ld)\n",d,cnt[d],tot);} return 0; }
  double p=atof(argv[2]); int D=atoi(argv[3]); double q=1-p; sG=pow(p/q,0.25);
  Chain C; C.build(p,D); size_t n=C.keys.size(); fprintf(stderr,"states %zu\n",n);
  if(mode=="asym"){ int nn=atoi(argv[4]), dmax=atoi(argv[5]);
    vector<double> B(n,1.0), Bp(n), Bn(n);
    for(int k=1;k<=nn;k++){ Bp=B; for(size_t i=0;i<n;i++){ if(C.dep[i]>D-k){ Bn[i]=0; continue;} Bn[i]=C.cw[i][0]*B[C.cid[i][0]]+C.cw[i][1]*B[C.cid[i][1]]; } swap(B,Bn); }
    for(size_t i=0;i<n;i++) if(C.dep[i]<=dmax){ auto&s=C.st[i]; printf("%d %d %d %d %d %d %d %.10g %.10g\n",C.dep[i],s[0],s[1],s[2],s[3],s[4],s[5],B[i],B[i]-Bp[i]); }
    return 0; }
  if(mode=="root"){ // B_n(root) for n = 1..D (exact horizon: B_n(x) uses depth <= dep(x)+n)
    vector<double> B(n,1.0), Bn(n);
    for(int k=1;k<=D;k++){ for(size_t i=0;i<n;i++){ if(C.dep[i]>D-k){ Bn[i]=0; continue;} Bn[i]=C.cw[i][0]*B[C.cid[i][0]]+C.cw[i][1]*B[C.cid[i][1]]; } swap(B,Bn); if(k%10==0) printf("n %d B %.8g\n",k,B[0]); }
    return 0; }
  if(mode=="export"){ FILE* fo=fopen(argv[4],"wb"); int nn=(int)n; fwrite(&nn,4,1,fo);
    for(size_t i=0;i<n;i++){ int rec[9]; rec[0]=C.dep[i]; for(int e=0;e<6;e++) rec[1+e]=C.st[i][e]; rec[7]=C.cid[i][0]; rec[8]=C.cid[i][1]; fwrite(rec,4,9,fo); double w[2]={C.cw[i][0],C.cw[i][1]}; fwrite(w,8,2,fo); }
    fclose(fo); return 0; }
  if(mode=="check"){ string cand=argv[4]; double c=atof(argv[5]), v0=atof(argv[6]); for(int k=7;k<argc;k++) PR.push_back(atof(argv[k]));
    auto VW=getCand(cand); vector<double> V(n), W(n);
    for(size_t i=0;i<n;i++){ Feat f=feat(C.st[i]); auto pr=VW(f); V[i]=pr.first; W[i]=pr.second; }
    int firstbad=INT_MAX; double worstW=0, worstV=0, minV=1e300; size_t badW=0, badV=0, badL=0; int exW=-1, exV=-1;
    vector<int> fb(D+1,0);
    for(size_t i=0;i<n;i++){ if(C.dep[i]>=D) continue; double kw=C.cw[i][0]*W[C.cid[i][0]]+C.cw[i][1]*W[C.cid[i][1]]; double kv=C.cw[i][0]*V[C.cid[i][0]]+C.cw[i][1]*V[C.cid[i][1]];
      double rW=kw/W[i], rV=kv/(V[i]+c*W[i]); if(V[i]<minV) minV=V[i];
      bool b=false; if(rW>1+1e-12){ badW++; b=true; if(rW>worstW){worstW=rW; exW=i;} } if(rV>1+1e-12){ badV++; b=true; if(rV>worstV){worstV=rV; exV=i;} } if(V[i]<v0){ badL++; b=true; }
      if(b){ fb[C.dep[i]]++; firstbad=min(firstbad,C.dep[i]); } }
    printf("cand %s c=%g v0=%g D=%d states=%zu firstbad=%d badW=%zu badV=%zu badLow=%zu worstW=%.6f worstV=%.6f minV=%.4g\n", cand.c_str(), c, v0, D, n, firstbad==INT_MAX?-1:firstbad, badW, badV, badL, worstW, worstV, minV);
    auto pr=[&](int i,const char* tag){ if(i<0) return; auto&s=C.st[i]; printf("  %s at depth %d scores %d %d %d %d %d %d\n",tag,C.dep[i],s[0],s[1],s[2],s[3],s[4],s[5]); };
    pr(exW,"worstW"); pr(exV,"worstV");
    return 0; }
  return 1;
}
