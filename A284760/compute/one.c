#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 powmod(u64 b,u64 e,u64 M){ u128 r=1,x=b%M; while(e){ if(e&1) r=r*x%M; x=x*x%M; e>>=1;} return (u64)r; }
static u64 sumpow(u64 p,u64 e,u64 M){ u128 s=0;
  #pragma omp parallel for reduction(+:s)
  for(u64 i=1;i<p;i++) s+=powmod(i,e,M);
  return (u64)(s%M); }
static long long inv(long long a,long long p){ a%=p; if(a<0)a+=p; long long r=1,e=p-2,x=a; while(e){ if(e&1) r=(u128)r*x%p; x=(u128)x*x%p; e>>=1;} return r; }
int main(int c,char**v){ u64 p=strtoull(v[1],0,10), l=p-3, m=p*p, M=m*p;
  u64 Al=sumpow(p,l,M), Al1=sumpow(p,l+p-1,M);
  long long u0=(Al/m)%p, u1=(Al1/m)%p, f0=(u128)u0*inv(l,p)%p, f1=(u128)u1*inv(l+p-1,p)%p;
  long long d=((f1-f0)%(long long)p+p)%p, s2=(u128)((p-f0)%p)*inv(d,p)%p;
  printf("p=%llu Al%%p^2=%llu  B_{p-3}/p mod p = %lld  s2 = %lld  Delta=%lld\n",(unsigned long long)p,(unsigned long long)(Al%m),u0,s2,d); }
