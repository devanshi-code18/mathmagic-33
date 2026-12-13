// Board shapes of Ford-Johnson (best-first convention) leaves, robustness via board depths.
// Usage: shapes K threads outfile
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
static int K;
struct Or { const int* rank; long games=0; bool better(int x,int y){games++; return rank[x]<rank[y];} };
static vector<int> fj(const vector<int>& xs, Or& o, vector<pair<int,int>>& lg){
  int n=xs.size(); if(n<=1) return xs;
  vector<pair<int,int>> prs;
  for(int i=0;i+1<n;i+=2){int a=xs[i],b=xs[i+1]; lg.push_back({a,b}); if(o.better(a,b)) prs.push_back({a,b}); else prs.push_back({b,a});}
  int strag=(n%2)?xs[n-1]:-1;
  vector<int> bigs; map<int,int> partner; for(auto&p:prs){bigs.push_back(p.first); partner[p.first]=p.second;}
  vector<int> sb=fj(bigs,o,lg); vector<int> asc(sb.rbegin(),sb.rend());
  vector<int> pend,bound; for(int b:asc){pend.push_back(partner[b]); bound.push_back(b);} if(strag>=0){pend.push_back(strag); bound.push_back(-1);}
  vector<int> chain=sb; chain.push_back(pend[0]); int m=pend.size();
  vector<long> t={1,3}; while(t.back()<m) t.push_back(t.back()+2*t[t.size()-2]);
  long prev=1;
  for(size_t k=1;k<t.size();k++){ long hi=min<long>(t[k],m);
    for(long i=hi;i>prev;i--){ int x=pend[i-1],bd=bound[i-1]; int lo=0; if(bd>=0) lo=find(chain.begin(),chain.end(),bd)-chain.begin()+1; int h2=chain.size();
      while(lo<h2){int mid=(lo+h2)/2; lg.push_back({x,chain[mid]}); if(o.better(x,chain[mid])) h2=mid; else lo=mid+1;}
      chain.insert(chain.begin()+lo,x);}
    prev=hi; if(hi==m) break;}
  return chain;
}
typedef vector<int> Shape;
// depth of identifying a Ferrers sub-diagram mu of lam by cell queries
static map<Shape,int> dcache; static mutex dmu;
static int solve(const vector<Shape>& c, const Shape& lam, map<vector<Shape>,int>& memo){
  if(c.size()<=1) return 0;
  auto it=memo.find(c); if(it!=memo.end()) return it->second;
  int lower=0; while((1ul<<lower)<c.size()) lower++;
  int best=1000;
  vector<tuple<size_t,int,int>> qs;
  for(size_t i=0;i<lam.size();i++) for(int j=0;j<lam[i];j++){ size_t na=0; for(auto&m:c) if(m[i]>j) na++; if(na==0||na==c.size()) continue; qs.push_back({max(na,c.size()-na),(int)i,j}); }
  sort(qs.begin(),qs.end());
  for(auto&[mx,i,j]:qs){ int lb=1; {int l=0; while((1ul<<l)<mx) l++; lb+=l;} if(lb>=best) continue;
    vector<Shape> A,B; for(auto&m:c) (m[i]>j?A:B).push_back(m);
    int v=1+max(solve(A,lam,memo),solve(B,lam,memo)); if(v<best) best=v; if(best==lower) break; }
  memo[c]=best; return best;
}
static void subs(const Shape& lam, size_t i, int prev, Shape& cur, vector<Shape>& out){
  if(i==lam.size()){out.push_back(cur);return;}
  for(int v=0; v<=min(prev,lam[i]); v++){cur.push_back(v); subs(lam,i+1,v,cur,out); cur.pop_back();}
}
static int depthOf(const Shape& lam){
  { lock_guard<mutex> g(dmu); auto it=dcache.find(lam); if(it!=dcache.end()) return it->second; }
  vector<Shape> c; Shape cur; subs(lam,0,1000,cur,c); map<vector<Shape>,int> memo; int d=solve(c,lam,memo);
  lock_guard<mutex> g(dmu); dcache[lam]=d; return d;
}
int main(int argc,char**argv){
  K=atoi(argv[1]); int th=atoi(argv[2]); string outf=argv[3];
  vector<int> base(K); iota(base.begin(),base.end(),0);
  vector<vector<int>> perms; {vector<int> p=base; do perms.push_back(p); while(next_permutation(p.begin(),p.end()));}
  long np=perms.size(); long S=0;
  vector<int> depths(np);
  omp_set_num_threads(th);
  #pragma omp parallel for reduction(max:S) schedule(static)
  for(long i=0;i<np;i++){Or o{perms[i].data()}; vector<pair<int,int>> lg; fj(base,o,lg); depths[i]=o.games; S=max(S,o.games);}
  printf("K=%d S=%ld perms=%ld\n",K,S,np); fflush(stdout);
  long bad=0; map<int,long> fh; set<Shape> allshapes;
  #pragma omp parallel
  { long lbad=0; map<int,long> lfh; set<Shape> lsh;
    #pragma omp for schedule(dynamic,1024)
    for(long pi=0;pi<np;pi++){
      Or o{perms[pi].data()}; vector<pair<int,int>> lg; vector<int> ord=fj(base,o,lg); long ell=o.games;
      vector<int> pos(K); for(int i=0;i<K;i++) pos[ord[i]]=i;
      vector<int> h(K-1);
      for(int c=1;c<K;c++){
        vector<int> best(c,K-c);
        for(auto&[x,y]:lg){int a=min(pos[x],pos[y]),b=max(pos[x],pos[y]); if(a<c&&c<=b&&!(a==c-1&&b==c)){int ii=c-1-a; best[ii]=min(best[ii],b-c);}}
        Shape lam; int r=K-c; for(int i=0;i<c;i++){r=min(r,best[i]); if(r==0) break; lam.push_back(r);}
        lsh.insert(lam); h[c-1]=depthOf(lam);
      }
      sort(h.rbegin(),h.rend()); int F=INT_MIN; for(int j=0;j<K-1;j++) F=max(F,h[j]+j-(K-1));
      lfh[F]++; if(F>S-ell) lbad++;
    }
    #pragma omp critical
    { bad+=lbad; for(auto&[f,n]:lfh) fh[f]+=n; allshapes.insert(lsh.begin(),lsh.end()); }
  }
  printf("robust violations=%ld shapes=%zu F-hist:",bad,allshapes.size()); for(auto&[f,n]:fh) printf(" %d:%ld",f,n); printf("\n");
  FILE* fo=fopen(outf.c_str(),"w"); for(auto& s:allshapes){ for(size_t i=0;i<s.size();i++) fprintf(fo,"%s%d",i?",":"",s[i]); fprintf(fo,"\n"); } fclose(fo);
}
