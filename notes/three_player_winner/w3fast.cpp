// Exact K=3 winner DP at rational rho = p/q = U/V, all N <= Nmax in one run.
// F(d,r) = sum over 2^r leaves of max_x sum_{top s=x} U^((r+M+S)/2) V^((r+M-S)/2), M = |d1|+|d2|+|d3|.
// F(d,r) = max_e [ c+ F(d+e_e, r-1) + c- F(d-e_e, r-1) ], c = 1 if |d_e| grows, U*V if it shrinks.
// P_W(3,N) = F(0,N) / (6 (U+V)^N). Unsigned multi-limb integers (L x 64 bits), overflow checked.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cstring>
#include <string>
#include <algorithm>
typedef unsigned __int128 u128;
template<int L> struct Big {
  uint64_t w[L];
  void zero(){ memset(w,0,sizeof w); }
  void set(uint64_t x){ zero(); w[0]=x; }
  bool operator<(const Big&o) const { for(int i=L-1;i>=0;i--){ if(w[i]!=o.w[i]) return w[i]<o.w[i]; } return false; }
  void add(const Big&o){ u128 c=0; for(int i=0;i<L;i++){ c+=(u128)w[i]+o.w[i]; w[i]=(uint64_t)c; c>>=64; } if(c){fprintf(stderr,"overflow add\n"); exit(1);} }
  void mul(uint64_t m){ u128 c=0; for(int i=0;i<L;i++){ c+=(u128)w[i]*m; w[i]=(uint64_t)c; c>>=64; } if(c){fprintf(stderr,"overflow mul\n"); exit(1);} }
  void mulbig(const Big&o){ uint64_t r[2*L]; memset(r,0,sizeof r);
    for(int i=0;i<L;i++){ if(!w[i]) continue; u128 c=0; for(int j=0;j<L;j++){ c+=(u128)w[i]*o.w[j]+r[i+j]; r[i+j]=(uint64_t)c; c>>=64; } int k=i+L; while(c){ c+=r[k]; r[k]=(uint64_t)c; c>>=64; k++; } }
    for(int i=L;i<2*L;i++) if(r[i]){fprintf(stderr,"overflow mulbig\n"); exit(1);} memcpy(w,r,sizeof w); }
  std::string str() const { // decimal
    Big t=*this; std::string s; bool nz=true;
    while(true){ bool allz=true; for(int i=0;i<L;i++) if(t.w[i]) allz=false; if(allz) break;
      u128 r=0; for(int i=L-1;i>=0;i--){ u128 cur=(r<<64)|t.w[i]; t.w[i]=(uint64_t)(cur/10); r=cur%10; } s.push_back('0'+(int)r); }
    if(s.empty()) s="0"; std::reverse(s.begin(),s.end()); (void)nz; return s; }
};
#ifndef LIMBS
#define LIMBS 8
#endif
typedef Big<LIMBS> B;
int Nmax; uint64_t U,V;
struct Layer { int Mmax; std::vector<long> base; std::vector<B> val;
  long idx(int a,int b,int c) const { int A=abs(a),Bb=abs(b); int cm=Mmax-A-Bb; return base[(a+Mmax)*(2*Mmax+1)+(b+Mmax)] + (c+cm); }
  void init(int M){ Mmax=M; base.assign((size_t)(2*M+1)*(2*M+1),-1); long n=0;
    for(int a=-M;a<=M;a++) for(int b=-M;b<=M;b++){ int cm=M-abs(a)-abs(b); if(cm<0) continue; base[(a+M)*(2*M+1)+(b+M)]=n; n+=2*cm+1; }
    val.resize(n); }
};
int main(int argc,char**argv){
  U=atoll(argv[1]); V=atoll(argv[2]); Nmax=atoi(argv[3]);
  // orders of players 0,1,2; pairs (0,1),(0,2),(1,2)
  int perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  std::vector<B> powU(Nmax+1), powV(Nmax+1); powU[0].set(1); powV[0].set(1);
  for(int i=1;i<(int)powU.size();i++){ powU[i]=powU[i-1]; powU[i].mul(U); powV[i]=powV[i-1]; powV[i].mul(V); }
  Layer prev, cur;
  for(int r=0;r<=Nmax;r++){
    cur.init(Nmax-r); int M0=Nmax-r;
    for(int a=-M0;a<=M0;a++) for(int b=-M0;b<=M0;b++){ int cm=M0-abs(a)-abs(b); if(cm<0) continue;
      for(int c=-cm;c<=cm;c++){ B &out=cur.val[cur.idx(a,b,c)]; int d[3]={a,b,c}; int M=abs(a)+abs(b)+abs(c);
        if(r==0){ B Z[3]; for(int x=0;x<3;x++) Z[x].zero();
          for(int s=0;s<6;s++){ int pos[3]; for(int i=0;i<3;i++) pos[perms[s][i]]=i;
            int S=(pos[0]<pos[1]?a:-a)+(pos[0]<pos[2]?b:-b)+(pos[1]<pos[2]?c:-c);
            B t=powU[(M+S)/2]; B t2=t; // U^((M+S)/2) * V^((M-S)/2)
            // multiply t by V^((M-S)/2): do by repeated mul (V small)
            if(V!=1) t2.mulbig(powV[(M-S)/2]);
            Z[perms[s][0]].add(t2); }
          B m=Z[0]; if(m<Z[1]) m=Z[1]; if(m<Z[2]) m=Z[2]; out=m;
        } else {
          B best; best.zero();
          for(int e=0;e<3;e++){ B tot; tot.zero();
            for(int sg=-1;sg<=1;sg+=2){ int d1[3]={d[0],d[1],d[2]}; d1[e]+=sg; B v=prev.val[prev.idx(d1[0],d1[1],d1[2])];
              if(abs(d1[e])<abs(d[e])) v.mul(U*V); tot.add(v); }
            if(best<tot) best=tot; }
          out=best; } } }
    if(getenv("L2CHECK") && r>=1 && r<=3){ long bad=0, tot=0; int M0b=Nmax-r;
      for(int a=-M0b;a<=M0b;a++) for(int b=-M0b;b<=M0b;b++){ int cm=M0b-abs(a)-abs(b); if(cm<0) continue;
        for(int c=-cm;c<=cm;c++){ int d[3]={a,b,c}; int M=abs(a)+abs(b)+abs(c);
          B Z[3]; for(int x=0;x<3;x++) Z[x].zero();
          for(int s=0;s<6;s++){ int pos[3]; for(int i=0;i<3;i++) pos[perms[s][i]]=i;
            int S=(pos[0]<pos[1]?a:-a)+(pos[0]<pos[2]?b:-b)+(pos[1]<pos[2]?c:-c);
            B t=powU[(M+S)/2]; if(V!=1) t.mulbig(powV[(M-S)/2]); Z[perms[s][0]].add(t); }
          int lead=0; for(int x=1;x<3;x++) if(Z[lead]<Z[x]) lead=x;
          B sec; sec.zero(); bool hs=false; for(int x=0;x<3;x++) if(x!=lead && (!hs || sec<Z[x])) { sec=Z[x]; hs=true; }
          bool isL[3]={false,false,false}; int pr[3][2]={{0,1},{0,2},{1,2}};
          for(int e=0;e<3;e++){ int i=pr[e][0], j=pr[e][1]; bool ok=false;
            // pair must consist of a top player and a player at the runner-up level (ties allowed)
            for(int ld=0; ld<3; ld++){ if(Z[ld]<Z[lead]) continue; int o = (i==ld)? j : (j==ld? i : -1); if(o<0) continue;
              if(!(Z[o]<sec)) ok=true; }
            isL[e]=ok; }
          B tv[3]; for(int e=0;e<3;e++){ tv[e].zero(); for(int sg=-1;sg<=1;sg+=2){ int d1[3]={d[0],d[1],d[2]}; d1[e]+=sg; B v=prev.val[prev.idx(d1[0],d1[1],d1[2])]; if(abs(d1[e])<abs(d[e])) v.mul(U*V); tv[e].add(v);} }
          B m=tv[0]; if(m<tv[1]) m=tv[1]; if(m<tv[2]) m=tv[2];
          bool l2opt=false; for(int e=0;e<3;e++) if(isL[e] && !(tv[e]<m)) l2opt=true;
          tot++; if(!l2opt){ bad++; if(r<=3) fprintf(stderr,"r=%d d=(%d,%d,%d) L2 not optimal\n", r, a, b, c); } } }
      fprintf(stderr,"L2CHECK r=%d states=%ld exceptions=%ld\n", r, tot, bad); if(r==3) exit(0); }
    printf("%d %s", r, cur.val[cur.idx(0,0,0)].str().c_str());
    if(r>=1){ int W[4][3]={{1,1,0},{1,0,0},{1,0,1},{2,0,1}}; for(int w=0;w<4;w++){ if(abs(W[w][0])+abs(W[w][1])+abs(W[w][2])>Nmax-r) continue; int*d=W[w]; B tv[3];
        for(int e=0;e<3;e++){ tv[e].zero(); for(int sg=-1;sg<=1;sg+=2){ int d1[3]={d[0],d[1],d[2]}; d1[e]+=sg; B v=prev.val[prev.idx(d1[0],d1[1],d1[2])]; if(abs(d1[e])<abs(d[e])) v.mul(U*V); tv[e].add(v);} }
        B m=tv[0]; if(m<tv[1]) m=tv[1]; if(m<tv[2]) m=tv[2]; printf(" (%d,%d,%d):", d[0],d[1],d[2]); const char*nm[3]={"AB","AC","BC"}; bool first=true;
        for(int e=0;e<3;e++) if(!(tv[e]<m)) { printf("%s%s", first?"":"/", nm[e]); first=false; } } }
    printf("\n"); fflush(stdout);
    std::swap(prev,cur);
  }
}
