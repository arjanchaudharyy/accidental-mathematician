#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using W = uint64_t;
using Vec = vector<W>;
W tri(W i){ return i*(i+1)/2; }
W expand[65536];
W bit(const Vec &v,W i){return (v[i/64]>>(i%64)) & 1;}
// Return the bits of P(q) through degree n, padded with zeros outside the interval.
Vec prefix_bits(W n) {
  if(n==0) return {1,0};
  W lim=n/4;
  Vec x=prefix_bits(lim);
  W len=lim/64+1;
  Vec y[4]; for(auto &r:y)r.resize(len);
  vector<W> starts[4];
  for(W j=0;tri(j)<=n;j++) starts[tri(j)%4].push_back(tri(j)/4);
  W block=2048, blocks=(len+block-1)/block;
#pragma omp parallel for schedule(dynamic)
  for(W job=0;job<4*blocks;job++){
    W r=job%4, lo=(job/4)*block, hi=min(len,lo+block);
    W *out=y[r].data();
    for(W k:starts[r]){
      W word=k/64, s=k%64;
      if(word>=hi) break;
      W start=max(lo,word+1);
      if(word>=lo) out[word]^=x[0]<<s;
      W t=(64-s)%64;
      if(s==0){
#pragma omp simd
        for(W i=start;i<hi;i++)out[i]^=x[i-word];
      } else {
#pragma omp simd
        for(W i=start;i<hi;i++)out[i]^=(x[i-word]<<s) | (x[i-word-1]>>t);
      }
    }
  }
  Vec z(4*len+1,0);
#pragma omp parallel for
  for(W i=0;i<len;i++){
    for(W t=0;t<4;t++){
       W v=0;
       for(W r=0;r<4;r++)v|=expand[(y[r][i]>>(16*t))&65535]<<r;
       z[4*i+t]=v;
    }
  }
  z.resize(n/64+2); z[n/64+1]=0;
  z[n/64]&=~W(0)>>(63-n%64);

  return z;
}
W eval(const Vec &v,W n){
  W p=0;
  for(W i=0;tri(i)<=n;i++)
    if((n-tri(i))%4==0)p^=bit(v,(n-tri(i))/4);
  return p;
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 W n=stoull(argv[1]); if(n>12000000000ULL)return 2;
 omp_set_num_threads(3);
 for(W i=0;i<65536;i++)for(W j=0;j<16;j++)expand[i]|=((i>>j)&1)<<(4*j);

 Vec p=prefix_bits(n/4);
 W m,r;
 while(cin>>m>>r){
  W k=0;
  for(;m*k+r<=n;k++)if(eval(p,m*k+r))break;
  cout<<k<<" "<<m<<" "<<r<<" "<<m*k+r<<" "<<(m*k+r<=n?"failed":"pending")<<"\n";
 }
}
