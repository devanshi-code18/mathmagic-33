// exploratory (NOT exact): long double DP, normalized by (1+rho)^r; reports optimal game sets at watch states for every r.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
typedef long double LD;
struct Layer { int Mmax; std::vector<long> base; std::vector<LD> val;
  long idx(int a,int b,int c) const { int cm=Mmax-abs(a)-abs(b); return base[(a+Mmax)*(2*Mmax+1)+(b+Mmax)] + (c+cm); }
  void init(int M){ Mmax=M; base.assign((size_t)(2*M+1)*(2*M+1),-1); long n=0;
    for(int a=-M;a<=M;a++) for(int b=-M;b<=M;b++){ int cm=M-abs(a)-abs(b); if(cm<0) continue; base[(a+M)*(2*M+1)+(b+M)]=n; n+=2*cm+1; } val.resize(n); } };
int main(int argc,char**argv){
  LD rho=strtold(argv[1],0); int N=atoi(argv[2]); LD tol=1e-15L;
  int perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  Layer prev,cur;
  for(int r=0;r<=N;r++){ cur.init(N-r); int M0=N-r;
    for(int a=-M0;a<=M0;a++) for(int b=-M0;b<=M0;b++){ int cm=M0-abs(a)-abs(b); if(cm<0) continue;
      for(int c=-cm;c<=cm;c++){ int d[3]={a,b,c}; int M=abs(a)+abs(b)+abs(c); LD &out=cur.val[cur.idx(a,b,c)];
        if(r==0){ LD Z[3]={0,0,0}; for(int s=0;s<6;s++){ int pos[3]; for(int i=0;i<3;i++) pos[perms[s][i]]=i;
            int S=(pos[0]<pos[1]?a:-a)+(pos[0]<pos[2]?b:-b)+(pos[1]<pos[2]?c:-c); Z[perms[s][0]]+=powl(rho,(M+S)/2); }
          out=fmaxl(Z[0],fmaxl(Z[1],Z[2])); }
        else { LD best=0; for(int e=0;e<3;e++){ LD tot=0; for(int sg=-1;sg<=1;sg+=2){ int d1[3]={d[0],d[1],d[2]}; d1[e]+=sg; LD v=prev.val[prev.idx(d1[0],d1[1],d1[2])]; if(abs(d1[e])<abs(d[e])) v*=rho; tot+=v; } tot/=(1+rho); if(tot>best) best=tot; } out=best; } } }
    printf("%d", r);
    if(r>=1){ int W[3][3]={{1,1,0},{1,0,0},{2,0,1}}; for(int w=0;w<3;w++){ int*d=W[w]; if(abs(d[0])+abs(d[1])+abs(d[2])>N-r) continue; LD tv[3];
        for(int e=0;e<3;e++){ tv[e]=0; for(int sg=-1;sg<=1;sg+=2){ int d1[3]={d[0],d[1],d[2]}; d1[e]+=sg; LD v=prev.val[prev.idx(d1[0],d1[1],d1[2])]; if(abs(d1[e])<abs(d[e])) v*=rho; tv[e]+=v; } tv[e]/=(1+rho); }
        LD m=fmaxl(tv[0],fmaxl(tv[1],tv[2])); printf(" (%d,%d,%d):",d[0],d[1],d[2]); const char*nm[3]={"AB","AC","BC"};
        for(int e=0;e<3;e++) printf("%s%.3Le", nm[e], (m-tv[e])/m); } }
    printf("\n"); fflush(stdout); std::swap(prev,cur); } }
