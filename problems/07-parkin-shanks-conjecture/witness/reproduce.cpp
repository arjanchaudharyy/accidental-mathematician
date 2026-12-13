// Standalone Jacobi recurrence. Bits are stored most significant first.
// Pull a 64-bit interval from child coefficients, padding with zero.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Word = std::uint64_t;
using Row = std::vector<Word>;
using Size = std::int64_t;
int sign(const Row& p, Size i) { return (p[i/64] >> (63-i%64))&1 ? -1 : 1; }

Row jacobi(Size n) {
    if(n==2) return Row{Word(3)<<62};
    if(n==1) return Row{Word(1)<<63};
    auto p=jacobi(n/4);
    const Size count=p.size(), chunk=1024;
    // Place a zero before the first word.
    p.insert(p.begin(),0);
    Row out((n+63)/64);
    std::vector<Size> shifts[4];
    for(Size k=0,t=0;t<n;t+=++k) shifts[t%4].push_back(t/4);
    #pragma omp parallel for schedule(dynamic)
    for(Size begin=0;begin<count;begin+=chunk) {
        const Size end=std::min(count,begin+chunk);
        Word lane[4][chunk]={};
        for(int r=0;r<4;r++) for(auto d:shifts[r]) {
            Size w=d/64;
            if(w>=end) break;
            int b=d%64;
            const Word* src=p.data()+1;
            Word* dest=lane[r];
            if(b==0) {
                for(Size i=std::max(w,begin);i<end;i++)
                    dest[i-begin]^=src[i-w];
            } else {
                for(Size i=std::max(w,begin);i<end;i++)
                    dest[i-begin]^=(src[i-w]>>b)|(src[i-w-1]<<(64-b));
            }
        }
        for(Size i=begin*64;i<std::min(end*64,n/4);i++)
            for(int r=0;r<4;r++) {
                Word bit=(lane[r][i/64-begin]>>(63-i%64))&1;
                out[i/16]|=bit<<(63-(4*i+r)%64);
            }
    }
    std::fprintf(stderr,"computed %lld\n",(long long)n);
    return out;
}
int main(int argc,char** argv){
    int j=argc==2 ? std::atoi(argv[1]) : 30;
    if(j<2 || j>31) return 2;
    Size N=Size(1)<<j;
    auto bits=jacobi(N);
    FILE* f=std::fopen("parity.bin","wb");
    if(!f || std::fwrite(bits.data(),8,bits.size(),f)!=bits.size() || std::fclose(f))return 3;
    using Wide=__int128_t;
    Wide a=0,b=0;
    Size s=0,t=0;
    bool found[9]={};
    Wide best=0,den=1;
    Size where=0,run=0;
    auto print=[](Wide x){
        char buf[64]; char *q=buf+63; *q=0;
        do{*--q=char('0'+x%10);x/=10;}while(x);
        std::printf(" %s",q);
    };
    for(Size i=1;i<=N/2;i++){
        s+=sign(bits,i-1);
        a+=Wide(s)*s;
        for(auto k:{2*i-2,2*i-1}){
            t+=sign(bits,k);
            b+=Wide(t)*t;
        }
        if((i&(i-1))==0) {
            std::printf("D %lld %lld",(long long)i,(long long)s);
            print(a); std::printf(" %lld",(long long)t); print(b); std::puts("");
        }
        Wide diff=b-4*a, square=Wide(i)*i;
        // Only multiply positive candidates. Cross products are below 2^126.
        if(b >= (Wide(1)<<66))return 4;
        if(diff>0 && diff*den>best*square){best=diff;den=square;where=i;}
        if(diff<=5*square)run=i;
        for(int c=4;c<=8;c++) if(!found[c] && diff>c*square){
            std::printf("FIRST %d %lld",c,(long long)i); print(a); print(b); std::puts("");
            found[c]=true;
        }
    }
    std::printf("MAX %lld",(long long)where); print(best); print(den); std::puts("");
    std::printf("LAST_PASS_5 %lld\n",(long long)run);
}
