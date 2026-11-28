// Irregular pairs (p,l), 4<=l<=p-3, for primes p<N, and their second p-adic digit data.
// p | B_l  <=>  p^2 | A_l = sum_{i<p} i^l   (A_m == p*B_m mod p^3 for the indices used here).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
static u64 powmod(u64 b, u64 e, u64 M){ u128 r=1, x=b%M; while(e){ if(e&1) r=(r*x)%M; x=(x*x)%M; e>>=1;} return (u64)r; }
static u64 sumpow(u64 p, u64 e, u64 M){ u64 s=0; for(u64 i=1;i<p;i++){ s+=powmod(i,e,M); if(s>=M) s-=M; } return s; }
static long long inv(long long a, long long p){ a%=p; if(a<0)a+=p; long long r=1,e=p-2,x=a; while(e){ if(e&1) r=r*x%p; x=x*x%p; e>>=1;} return r; }
int main(int argc,char**argv){
  int N=atoi(argv[1]);
  char *comp=calloc(N,1); for(int i=2;(long)i*i<N;i++) if(!comp[i]) for(int j=i*i;j<N;j+=i) comp[j]=1;
  int np=0; int *pr=malloc(sizeof(int)*N); for(int i=N-1;i>=5;i--) if(!comp[i]) pr[np++]=i;  // descending for load balance
  #pragma omp parallel for schedule(dynamic,1)
  for(int k=0;k<np;k++){
    u64 p=pr[k], m=p*p, mu=(~(u64)0)/m;
    u64 *v=malloc(8*p), *sq=malloc(8*p);
    for(u64 i=1;i<p;i++){ sq[i]=(i*i)%m; v[i]=(sq[i]*sq[i])%m; }
    char line[256];
    for(u64 l=4;l+3<=p;l+=2){
      u64 s=0; for(u64 i=1;i<p;i++) s+=v[i];
      if(s%m==0){
        u64 M=m*p;
        u64 Al=sumpow(p,l,M), Al1=sumpow(p,l+p-1,M);
        u64 t=(l+3)%p, r=l+t*(p-1);
        u64 Ar=sumpow(p,r,M);
        long long u0=(Al/m)%p, u1=(Al1/m)%p, ur=(Ar%m==0)?(long long)((Ar/m)%p):-1;
        long long f0=u0*inv(l,p)%p, f1=u1*inv((long long)l+p-1,p)%p;
        long long d=((f1-f0)%(long long)p+p)%p, s2=-1;
        if(d) s2=((p-f0)%p)*inv(d,p)%p;
        snprintf(line,sizeof line,"%llu %llu %lld %lld %lld %lld %llu\n",(unsigned long long)p,(unsigned long long)l,u0,s2,d,ur,(unsigned long long)r);
        #pragma omp critical
        { fputs(line,stdout); fflush(stdout); }
      }
      for(u64 i=1;i<p;i++){ u64 x=v[i]*sq[i]; u64 q=(u64)(((u128)x*mu)>>64); u64 y=x-q*m; while(y>=m) y-=m; v[i]=y; }
    }
    free(v); free(sq);
  }
  return 0;
}
