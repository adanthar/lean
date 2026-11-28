// Odd n <= X in the open composite core: every prime factor p is >= 5, p-1 does not divide n-3,
// and (p, (n-3) mod (p-1)) is an irregular pair. Uses the pair table for p < PMAX.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  long X=atol(argv[1]); int PMAX=atoi(argv[2]); FILE*f=fopen(argv[3],"r");
  // irregular index sets as sorted lists per p
  int *cnt=calloc(PMAX,sizeof(int)); int (*L)[16]=calloc(PMAX,sizeof *L);
  long p,l,a,b,c,d,r;
  while(fscanf(f,"%ld %ld %ld %ld %ld %ld %ld",&p,&l,&a,&b,&c,&d,&r)==7) if(p<PMAX) L[p][cnt[p]++]=(int)l;
  unsigned int *spf=calloc(X+1,sizeof(unsigned int));
  for(long i=2;i<=X;i++) if(!spf[i]) for(long j=i;j<=X;j+=i) if(!spf[j]) spf[j]=(int)i;
  long ncore=0, nunknown=0;
  for(long n=5;n<=X;n+=2){
    long m=n; int ok=1, unk=0, nf=0;
    while(m>1){ long q=spf[m]; while(m%q==0) m/=q; nf++;
      if(q==3){ ok=0; break; }
      if(q>=PMAX){ unk=1; continue; }
      if(cnt[q]==0){ ok=0; break; }
      long e=(n-3)%(q-1); int hit=0; for(int k=0;k<cnt[q];k++) if(L[q][k]==e) hit=1;
      if(!hit){ ok=0; break; }
    }
    if(!ok) continue;
    if(unk){ nunknown++; continue; }
    ncore++; printf("%ld\n",n);
  }
  fprintf(stderr,"core n <= %ld (all factors < %d): %ld ; undecided (a factor >= %d): %ld\n",X,PMAX,ncore,PMAX,nunknown);
  return 0;
}
