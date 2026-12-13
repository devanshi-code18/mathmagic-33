// Independent check of w3fast.cpp: K=3 winner DP in hexagon coordinates with global-N leaf weights (no |d| normalisation).
// X1 = S(ABC) = a+b+c, X2 = S(ACB) = a+b-c, X3 = S(CAB) = a-b-c (a=dAB, b=dAC, c=dBC); the six orders have S = +-X1, +-X2, +-X3
// on the hexagon ABC, ACB, CAB, CBA, BCA, BAC = (X1, X2, X3, -X1, -X2, -X3); top pairs (ABC,ACB), (CAB,CBA), (BCA,BAC).
// Games: A-B adds +-(1,1,1), A-C adds +-(1,1,-1), B-C adds +-(1,-1,-1) to X.
// G_t(X) = sum over leaves below of max over top pairs of sum U^((N+S)/2) V^((N-S)/2); G_N(0) = 6 (U+V)^N P_W(3,N).
// One run per N. Usage: ./w3hex U V N
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
typedef unsigned __int128 u128;
#ifndef LIMBS
#define LIMBS 8
#endif
struct B { uint64_t w[LIMBS];
  void zero(){ memset(w,0,sizeof w); }
  bool operator<(const B&o) const { for(int i=LIMBS-1;i>=0;i--) if(w[i]!=o.w[i]) return w[i]<o.w[i]; return false; }
  void add(const B&o){ u128 c=0; for(int i=0;i<LIMBS;i++){ c+=(u128)w[i]+o.w[i]; w[i]=(uint64_t)c; c>>=64; } if(c){fprintf(stderr,"ovf\n");exit(1);} }
  void mul(uint64_t m){ u128 c=0; for(int i=0;i<LIMBS;i++){ c+=(u128)w[i]*m; w[i]=(uint64_t)c; c>>=64; } if(c){fprintf(stderr,"ovf\n");exit(1);} }
  std::string str() const { B t=*this; std::string s; while(true){ bool z=true; for(int i=0;i<LIMBS;i++) if(t.w[i]) z=false; if(z) break;
      u128 r=0; for(int i=LIMBS-1;i>=0;i--){ u128 cur=(r<<64)|t.w[i]; t.w[i]=(uint64_t)(cur/10); r=cur%10; } s.push_back('0'+(int)r); }
    if(s.empty()) s="0"; std::reverse(s.begin(),s.end()); return s; } };
int N; uint64_t U,V;
// index states by X in a box |Xi| <= t with Xi = t mod 2 (all three same parity as t), restricted to the image of {M <= t}
struct Layer { int t; std::vector<int> idx; std::vector<B> val; int W;
  static void toD(int X1,int X2,int X3,int&a,int&b,int&c){ a=(X1+X3)/2; b=(X2-X3)/2; c=(X1-X2)/2; }
  long key(int X1,int X2,int X3) const { return ((long)(X1+t)*W+(X2+t))*W+(X3+t); }
  void init(int tt){ t=tt; W=2*t+1; idx.assign((size_t)W*W*W,-1); int n=0;
    for(int X1=-t;X1<=t;X1++) for(int X2=-t;X2<=t;X2++) for(int X3=-t;X3<=t;X3++){
      if(((X1-t)&1)||((X2-t)&1)||((X3-t)&1)) continue; int a,b,c; toD(X1,X2,X3,a,b,c); if(abs(a)+abs(b)+abs(c)>t) continue;
      idx[key(X1,X2,X3)]=n++; }
    val.resize(n); }
  B& at(int X1,int X2,int X3){ return val[idx[key(X1,X2,X3)]]; } };
int main(int argc,char**argv){
  U=atoll(argv[1]); V=atoll(argv[2]); N=atoi(argv[3]);
  std::vector<B> pu(N+1), pv(N+1); pu[0].zero(); pu[0].w[0]=1; pv[0]=pu[0];
  for(int i=1;i<=N;i++){ pu[i]=pu[i-1]; pu[i].mul(U); pv[i]=pv[i-1]; pv[i].mul(V); }
  auto wt=[&](int S){ // U^((N+S)/2) V^((N-S)/2)
    B r=pu[(N+S)/2]; int k=(N-S)/2; if(V!=1){ for(int i=0;i<k;i++) r.mul(V); } return r; };
  Layer nxt, cur; nxt.init(N);
  for(int X1=-N;X1<=N;X1++) for(int X2=-N;X2<=N;X2++) for(int X3=-N;X3<=N;X3++){
    long k=nxt.key(X1,X2,X3); if(nxt.idx[k]<0) continue; B &o=nxt.val[nxt.idx[k]];
    B p1=wt(X1); B t1=wt(X2); p1.add(t1);        // A on top: ABC, ACB
    B p2=wt(X3); B t2=wt(-X1); p2.add(t2);       // C on top: CAB, CBA
    B p3=wt(-X2); B t3=wt(-X3); p3.add(t3);      // B on top: BCA, BAC
    B m=p1; if(m<p2) m=p2; if(m<p3) m=p3; o=m; }
  int G[3][3]={{1,1,1},{1,1,-1},{1,-1,-1}};
  for(int t=N-1;t>=0;t--){ cur.init(t);
    for(int X1=-t;X1<=t;X1++) for(int X2=-t;X2<=t;X2++) for(int X3=-t;X3<=t;X3++){
      long k=cur.key(X1,X2,X3); if(cur.idx[k]<0) continue; B best; best.zero();
      for(int g=0;g<3;g++){ B s=nxt.at(X1+G[g][0],X2+G[g][1],X3+G[g][2]); B s2=nxt.at(X1-G[g][0],X2-G[g][1],X3-G[g][2]); s.add(s2); if(best<s) best=s; }
      cur.val[cur.idx[k]]=best; }
    std::swap(cur,nxt); }
  printf("%d %s\n", N, nxt.at(0,0,0).str().c_str());
}
