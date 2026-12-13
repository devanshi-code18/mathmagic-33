#define main mm_main
#include "mm.c"
#undef main
int main(int argc,char**argv){ K=atoi(argv[1]); init_pairs(); srand(1); int bad=0;
 for(int it=0;it<100000;it++){ int8_t d[45]; for(int p=0;p<NP;p++) d[p]=(rand()%5)-2; if(it%3==0) for(int p=0;p<NP;p++) d[p]=(rand()%3==0)?(rand()%3-1):0;
  uint8_t k1[48],k2[48]; canon(d,k1,NULL);
  int pm[10]; for(int i=0;i<K;i++)pm[i]=i; for(int i=K-1;i>0;i--){int j=rand()%(i+1);int t=pm[i];pm[i]=pm[j];pm[j]=t;}
  int8_t e[45]; for(int p=0;p<NP;p++){int i=pm[PI[p]],j=pm[PJ[p]]; e[PID[i][j]] = i<j? d[p] : -d[p];}
  canon(e,k2,NULL); if(memcmp(k1,k2,NP)) bad++; }
 printf("bad=%d\n",bad); }
