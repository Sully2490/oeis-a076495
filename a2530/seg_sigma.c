// Independent segmented sigma sieve (no Sage/PARI). Finds, for each residue r in [RLO,RHI], the smallest x in [XLO,XHI] with sigma(x)%x==r.
// usage: seg_sigma XLO XHI RLO RHI   -> prints "r x" for first hits found in this range (per residue; min within range)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
#define SEG (1<<22)
int main(int argc,char**argv){
  u64 XLO=strtoull(argv[1],0,10), XHI=strtoull(argv[2],0,10); int RLO=atoi(argv[3]), RHI=atoi(argv[4]);
  u64 sq=(u64)sqrt((double)XHI)+2; char*comp=calloc(sq+1,1); u64*pr=malloc(sizeof(u64)*sq); size_t np=0;
  for(u64 i=2;i<=sq;i++){ if(!comp[i]){pr[np++]=i; for(u64 j=i*i;j<=sq;j+=i) comp[j]=1;} }
  u64*first=calloc(RHI+1,sizeof(u64));
  u64*rem=malloc(sizeof(u64)*SEG), *sg=malloc(sizeof(u64)*SEG);
  for(u64 L=XLO; L<=XHI; L+=SEG){
    u64 H=L+SEG-1; if(H>XHI) H=XHI; u64 n=H-L+1;
    for(u64 i=0;i<n;i++){rem[i]=L+i; sg[i]=1;}
    for(size_t pi=0;pi<np;pi++){ u64 p=pr[pi]; if(p*p>H) break;
      u64 s=((L+p-1)/p)*p;
      for(u64 m=s;m<=H;m+=p){ u64 i=m-L; u64 v=rem[i]; u64 pe=1, t=1; // sigma(p^e)=1+p+..+p^e
        u64 term=1; u64 sum=1; while(v%p==0){ v/=p; term*=p; sum+=term; }
        rem[i]=v; sg[i]*=sum; }
    }
    for(u64 i=0;i<n;i++){ u64 x=L+i; u64 s=sg[i]; if(rem[i]>1) s*= (rem[i]+1);
      if(x>1){ u64 r=s%x; if(r>=(u64)RLO && r<=(u64)RHI && r<x && first[r]==0) first[r]=x; } }
  }
  for(int r=RLO;r<=RHI;r++) if(first[r]) printf("%d %llu\n",r,(unsigned long long)first[r]);
  return 0;
}
