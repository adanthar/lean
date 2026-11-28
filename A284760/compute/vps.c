// v_p(S(n)) (capped at K) for S(n) = sum_{i=1}^{n-1} i^(n-2), computed mod p^K (p^K < 2^64).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 powmod(u64 b,u64 e,u64 M){ u128 r=1,x=b%M; while(e){ if(e&1) r=r*x%M; x=x*x%M; e>>=1;} return (u64)r; }
int main(int argc,char**argv){
  u64 n=strtoull(argv[1],0,10), p=strtoull(argv[2],0,10); int K=atoi(argv[3]);
  u64 M=1; for(int k=0;k<K;k++) M*=p;
  u128 s=0;
  #pragma omp parallel
  { u128 loc=0;
    #pragma omp for schedule(static)
    for(u64 i=1;i<n;i++){ loc+=powmod(i,n-2,M); if(loc>=((u128)M<<20)) loc%=M; }
    #pragma omp critical
    { s+=loc%M; }
  }
  u64 r=(u64)(s%M); int v=0; u64 t=r; if(t==0) v=K; else while(t%p==0){ t/=p; v++; }
  printf("n=%llu p=%llu  v_p(S(n)) %s %d\n",(unsigned long long)n,(unsigned long long)p,(r==0)?">=":"=",v);
  return 0;
}
