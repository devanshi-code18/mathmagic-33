// K=3 exact optimal error DP (ranking or winner), log domain, OpenMP.
// state d = (d01, d02, d12) net wins (i over j). Each game on pair g moves d_g by +-1.
// Leaf error weight E0(d) = sum_sigma L_sigma - max_target, L_sigma = rho^{S_sigma/2}.
// E_r(d) = min_g [E_{r-1}(d+e_g) + E_{r-1}(d-e_g)]  (both outcomes, counting measure)
// error(N) = (pq)^{N/2}/6 * E_N(0).  We print error*F^-N.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static int N; static long W; // W = 2N+1
#define ID(a,b,c) (((long)((a)+N)*W+((b)+N))*W+((c)+N))
static inline double lae(double x,double y){ if(x<y){double t=x;x=y;y=t;} if(y==-INFINITY) return x; return x+log1p(exp(y-x)); }
int main(int argc,char**argv){
  double p=atof(argv[1]); N=atoi(argv[2]); int mode=atoi(argv[3]); // mode 0 ranking, 1 winner
  double q=1-p, lr=0.5*log(p/q);
  W=2*N+1; long S=W*W*W;
  double *A=malloc(S*sizeof(double)),*B=malloc(S*sizeof(double));
  // orders of 3 players: list of (top,mid,bot); S_sigma = d(top,mid)+d(top,bot)+d(mid,bot)
  int ord[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  // leaf
  #pragma omp parallel for schedule(static)
  for(int a=-N;a<=N;a++) for(int b=-N;b<=N;b++) for(int c=-N;c<=N;c++){
    if(((a+b+c-N)%2+2)%2!=0){A[ID(a,b,c)]=INFINITY;continue;}
    double d[3][3]={{0,a,b},{-a,0,c},{-b,-c,0}};
    double ls[6]; double mx=-1e300;
    for(int k=0;k<6;k++){int*o=ord[k]; double s=d[o[0]][o[1]]+d[o[0]][o[2]]+d[o[1]][o[2]]; ls[k]=lr*s; if(ls[k]>mx)mx=ls[k];}
    double e=0;
    if(mode==0){ int km=0; for(int k=1;k<6;k++) if(ls[k]>ls[km]) km=k;
      for(int k=0;k<6;k++) if(k!=km) e+=exp(ls[k]-mx); }
    else { double wx[3]={0,0,0}; for(int k=0;k<6;k++) wx[ord[k][0]]+=exp(ls[k]-mx);
      int xm=0; for(int x=1;x<3;x++) if(wx[x]>wx[xm]) xm=x;
      for(int k=0;k<6;k++) if(ord[k][0]!=xm) e+=exp(ls[k]-mx); }
    A[ID(a,b,c)]= (e<=0)? -INFINITY : mx+log(e);
  }
  for(int r=1;r<=N;r++){
    int R=N-r;
    #pragma omp parallel for schedule(static)
    for(int a=-R;a<=R;a++) for(int b=-R;b<=R;b++) for(int c=-R;c<=R;c++){
      if(((a+b+c-R)%2+2)%2!=0) continue;
      double v0=lae(A[ID(a+1,b,c)],A[ID(a-1,b,c)]);
      double v1=lae(A[ID(a,b+1,c)],A[ID(a,b-1,c)]);
      double v2=lae(A[ID(a,b,c+1)],A[ID(a,b,c-1)]);
      B[ID(a,b,c)]=fmin(v0,fmin(v1,v2));
    }
    double*T=A;A=B;B=T;
  }
  double lE=A[ID(0,0,0)];
  double F=pow(p,2.0/3)*pow(q,1.0/3)+pow(q,2.0/3)*pow(p,1.0/3);
  double lerr=0.5*N*log(p*q)-log(6.0)+lE;
  printf("%d %.12g %.12g\n",N,exp(lerr),exp(lerr-N*log(F)));
  return 0;
}
