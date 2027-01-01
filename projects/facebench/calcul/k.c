#include <stdint.h>
#include <stdio.h>
#include <time.h>
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e3+t.tv_nsec/1e6;}
__attribute__((noinline)) static int64_t dot(const int64_t*a,const int64_t*b,long n){int64_t s=0;for(long i=0;i<n;i++)s+=a[i]*b[i];return s;}
__attribute__((noinline)) static void matmul(double*restrict c,const double*a,const double*b,long n){for(long i=0;i<n;i++)for(long k=0;k<n;k++){double x=a[i*n+k];for(long j=0;j<n;j++)c[i*n+j]+=x*b[k*n+j];}}
__attribute__((noinline)) static int64_t gather(const int64_t*a,const uint32_t*idx,long n){uint64_t s=0;for(long i=0;i<n;i++)s+=a[idx[i]];return s;}
__attribute__((noinline)) static void hist(uint32_t*h,const uint32_t*k,long n){for(long i=0;i<n;i++)h[k[i]&65535]++;}
__attribute__((noinline)) static int64_t collatz(long lo,long hi){int64_t t=0;for(long i=lo;i<hi;i++){long x=i;for(int k=0;k<1000;k++){if(x==1)break;x=x%2==0?x/2:3*x+1;t++;}}return t;}
static int64_t a[65536],b[65536];static uint32_t idx[65536],h[65536];static double x[65536],y[65536],z[65536];
int main(){long seed=now()>0;uint64_t r=seed;for(long i=0;i<65536;i++){r=r*6364136223846793005ull+1442695040888963407ull;a[i]=r>>40;b[i]=r>>50;idx[i]=(r>>33)&65535;x[i]=(double)(int64_t)(r>>60);y[i]=(double)(int64_t)(r>>61);}
double t=now();uint64_t acc=0;for(int k=0;k<2000;k++){acc+=dot(a,b,65536);a[k]++;}printf("dot_ms %d\ndot %lld\n",(int)(now()-t),(long long)acc);
t=now();for(int k=0;k<4;k++)matmul(z,x,y,256);printf("matmul_ms %d\nmatmul %lld\n",(int)(now()-t),(long long)z[1234]);
t=now();uint64_t g=0;for(int k=0;k<2000;k++){g+=gather(a,idx,65536);a[k]++;}printf("gather_ms %d\ngather %lld\n",(int)(now()-t),(long long)g);
t=now();for(int k=0;k<2000;k++){hist(h,idx,65536);idx[k]++;}printf("hist_ms %d\nhist %u\n",(int)(now()-t),h[77]);
t=now();int64_t c=collatz(seed,1000000+seed);printf("collatz_ms %d\ncollatz %lld\n",(int)(now()-t),(long long)c);}
