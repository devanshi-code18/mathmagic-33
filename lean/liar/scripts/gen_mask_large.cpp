// Untrusted expander for the large T3 sign-mask table. Lean checks the output.
// Build with: c++ -O3 -std=c++17 gen_mask_large.cpp -o gen-mask-large
// Usage: gen-mask-large K S input/Kx.json output/Kx.packed
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <iterator>
#include <limits>
#include <numeric>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using Mask = uint32_t;
using Matrix = uint64_t;
using Perm = std::array<uint8_t, 8>;
struct Pair { int lo, hi; };
struct Move { int pair; Perm reorder; };
int K, S, D, P;
std::vector<Pair> pairs;
int pairId[8][8];
std::vector<int> adjacent;
Matrix matrixChunk[4][128];
uint64_t wideChunk[4][128];
Mask adjacentMask;
constexpr int missing = -128;

int pop(Mask m) { return __builtin_popcount(m); }
Matrix bit(int a, int b) { return Matrix(1) << (8*a+b); }
uint8_t followers(Matrix R, int a) { return uint8_t(R >> (8*a)); }
bool before(Matrix R, int a, int b) { return (R & bit(a,b)) != 0; }
bool comparable(Matrix R, int a, int b) { return before(R,a,b) || before(R,b,a); }

Matrix direct(Mask m) {
  Matrix r = 0;
  for (int j=0; j<4; ++j) { r |= matrixChunk[j][m&127]; m >>= 7; }
  return r;
}
uint64_t wide(Mask m) {
  uint64_t r = 0;
  for (int j=0; j<4; ++j) { r |= wideChunk[j][m&127]; m >>= 7; }
  return r;
}
Matrix closure(Matrix r) {
  for (int j=0; j<K; ++j) {
    Matrix out = followers(r,j);
    for (int i=0; i<K; ++i) if (before(r,i,j)) r |= out << (8*i);
  }
  return r;
}
Matrix with(Matrix r, int a, int b) {
  Matrix out = followers(r,b) | (1u<<b);
  for (int i=0; i<K; ++i) if (i==a || before(r,i,a)) r |= out << (8*i);
  return r;
}

struct Memo { int n = -1; int lo = -1; int hi = 32; int exact = -1; };
std::unordered_map<Matrix,Memo> memo;
std::unordered_map<Matrix,Move> moves;

std::array<int,8> predecessors(Matrix r) {
  std::array<int,8> pred{};
  for (int i=0; i<K; ++i) {
    unsigned x = followers(r,i);
    while (x) { int j = __builtin_ctz(x); x &= x-1; pred[j] |= 1<<i; }
  }
  return pred;
}
int extCount(Matrix r) {
  Memo &m=memo[r];
  if (m.n>=0) return m.n;
  auto pred=predecessors(r);
  int dp[256]{}; dp[0]=1;
  int all=(1<<K)-1;
  for (int s=0; s<all; ++s) if (dp[s]) {
    int unplaced=all^s;
    for (int x=unplaced; x; x&=x-1) {
      int i=__builtin_ctz(x);
      if (!(pred[i]&unplaced)) dp[s|(1<<i)] += dp[s];
    }
  }
  return m.n=dp[all];
}

bool canSort(Matrix r, int k) {
  int n=extCount(r);
  if (n<=1) return true;
  if (n > (1<<k)) return false;
  Memo old=memo[r];
  if (k<=old.lo) return false;
  if (k>=old.hi) return true;
  std::vector<std::tuple<int,Matrix,Matrix>> choices;
  for (Pair p:pairs) if (!comparable(r,p.lo,p.hi)) {
    auto y=with(r,p.lo,p.hi), z=with(r,p.hi,p.lo);
    auto worst=std::max(extCount(y),extCount(z));
    if (worst <= (1<<(k-1))) choices.emplace_back(worst,y,z);
  }
  std::sort(choices.begin(),choices.end());
  for (auto [balance,y,z]:choices) if (canSort(y,k-1)&&canSort(z,k-1)) {
    Memo &m=memo[r]; m.hi=std::min(m.hi,k); return true;
  }
  Memo &m=memo[r]; m.lo=std::max(m.lo,k); return false;
}
int depth(Matrix r) {
  int n=extCount(r);
  int h=memo[r].exact;
  if (h>=0) return h;
  h=0;
  while (n>(1<<h)) ++h;
  while (!canSort(r,h)) ++h;
  return memo[r].exact=h;
}

Perm firstExtension(Matrix r) {
  Perm p{};
  auto pred=predecessors(r);
  int placed=0;
  for (int i=0; i<K; ++i) {
    int newPlayer=-1;
    for (int j=0; j<K; ++j) if (!(placed>>j&1) && (pred[j]&~placed)==0) {
      newPlayer=j; break;
    }
    assert(newPlayer>=0);
    p[i]=newPlayer;
    placed |= 1<<newPlayer;
  }
  return p;
}
Move choose(Matrix r) {
  if (auto it=moves.find(r); it!=moves.end()) return it->second;
  int h=depth(r);
  assert(h>0);
  for (int e=0; e<P; ++e) {
    auto [u,v]=pairs[e];
    if (comparable(r,u,v)) continue;
    Matrix y=with(r,u,v),z=with(r,v,u);
    if (canSort(y,h-1)&&canSort(z,h-1)) {
      Move m{e,firstExtension(z)};
      moves.emplace(r,m);
      return m;
    }
  }
  std::abort();
}
Perm inverse(Perm p,int n) {
  Perm q{};
  for (int i=0; i<n; ++i) q[p[i]]=i;
  return q;
}
Mask reorient(Mask m, const Perm& p) {
  Perm q=inverse(p,K);
  Mask r=0;
  while (m) {
    Pair z=pairs[__builtin_ctz(m)];
    m &= m-1;
    r |= Mask(1)<<pairId[q[z.lo]][q[z.hi]];
  }
  return r;
}

void encode(char*& p, uint64_t u, int n) {
  while (n--) { *p++=char(48+(u&63)); u>>=6; }
  assert(u==0);
}
uint64_t packPerm(const Perm& p,int n) {
  uint64_t u=0;
  for (int i=0;i<n;++i) u|=uint64_t(p[i])<<(3*i);
  return u;
}
void emit(std::ofstream& out, Mask m, int credit, int tag, const Perm& p, int n) {
  char data[21]; char* i=data;
  encode(i,wide(m),11); encode(i,credit+32,1); encode(i,tag,1);
  encode(i,packPerm(p,n),4); encode(i,packPerm(inverse(p,n),n),4);
  assert(i==data+21);
  out.write(data,sizeof data);
}

int main(int argc,char** argv) {
  assert(argc==5);
  K=std::stoi(argv[1]); S=std::stoi(argv[2]);
  assert(2<=K && K<=8);
  D=K-1;
  for (int i=0;i<K;++i) for (int j=i+1;j<K;++j) {
    pairId[i][j]=pairId[j][i]=pairs.size(); pairs.push_back({i,j});
  }
  P=pairs.size();
  for (int i=0;i<D;++i) { adjacent.push_back(pairId[i][i+1]); adjacentMask|=Mask(1)<<adjacent.back(); }
  for (int j=0;j<4;++j) for (int x=0;x<128;++x) for(int t=0;t<7;++t)
    if ((x>>t&1) && 7*j+t<P) {
      auto [u,v]=pairs[7*j+t]; matrixChunk[j][x]|=bit(u,v); wideChunk[j][x]|=uint64_t(1)<<(u*K+v);
    }
  std::ifstream in(argv[3]); assert(in);
  std::string json((std::istreambuf_iterator<char>(in)),{});
  size_t start=json.find('[',json.find("\"labels\"")); assert(start!=std::string::npos);
  auto p=json.find('[',start+1);
  std::vector<Mask> positives;
  std::vector<int8_t> val(size_t(1)<<P,missing);
  while (p!=std::string::npos) {
    size_t end=json.find(']',p+1); assert(end!=std::string::npos);
    const char* first=json.c_str()+p+1;
    char* tail=nullptr;
    auto m=static_cast<Mask>(std::strtoul(first,&tail,10));
    assert(tail!=first);
    while (*tail==' ') ++tail;
    assert(*tail==',');
    first=tail+1;
    auto g=static_cast<int>(std::strtol(first,&tail,10));
    assert(tail!=first);
    assert(m<val.size() && (m&adjacentMask)==adjacentMask && val[m]==missing && g<=S);
    val[m]=std::max(g,S-P+pop(m)); positives.push_back(m);
    p=json.find('[',end+1);
  }
  assert(!positives.empty());
  std::array<std::vector<Mask>,29> bucket;
  uint64_t zeroRows=0;
  auto assign=[&](Mask m,int g){
    if ((m&adjacentMask)==adjacentMask) { assert(val[m]!=missing && g<=val[m]); return; }
    int n=pop(m);
    g=std::max(g,S-P+n);
    assert(g<S);
    if (val[m]==missing) bucket[n].push_back(m);
    val[m]=std::max(int(val[m]),g);
  };
  std::ofstream out(argv[4],std::ios::binary); assert(out);
  assign(0,0);
  for (Mask m : positives) {
    std::array<int,7> depthAt{};
    for (int i=0;i<D;++i) depthAt[i]=depth(closure(direct(m^(Mask(1)<<adjacent[i]))));
    std::array<int,7> order{}; std::iota(order.begin(),order.end(),0);
    std::stable_sort(order.begin(),order.begin()+D,[&](int a,int b){return depthAt[a]>depthAt[b];});
    Perm rank{};
    for (int j=0;j<D;++j) {
      const int i=order[j]; rank[i]=j;
      assign(m^(Mask(1)<<adjacent[i]),val[m]+j-D);
    }
    emit(out,m,val[m],0,rank,D);
  }
  for (int t=0;t<=P;++t) {
    for(Mask m:bucket[t]) {
      Move mv=choose(closure(direct(m)));
      assert(!(m>>mv.pair&1));
      Pair pair=pairs[mv.pair];
      Mask y=m|(Mask(1)<<mv.pair);
      Mask z=reorient(y,mv.reorder);
      assert(pop(y)==t+1 && pop(z)==t+1);
      assign(y,int(val[m])+1);
      assign(z,int(val[m])+1);
      emit(out,m,val[m],1+pair.lo*K+pair.hi,mv.reorder,K);
      ++zeroRows;
    }
    std::vector<Mask>().swap(bucket[t]);
  }
  assert(out);
  std::cout<<"K="<<K<<" positive="<<positives.size()<<" zero="<<zeroRows
    <<" depth memo="<<memo.size()<<" zero rules="<<moves.size()<<"\n";
}
