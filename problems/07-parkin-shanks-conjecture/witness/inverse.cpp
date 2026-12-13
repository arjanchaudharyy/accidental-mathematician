// Verify E(q) times the candidate equals 1 through degree 2^j - 1.
// Input is an array of native 64-bit words with earliest bits at the top.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using I=std::int64_t;
using U=std::uint64_t;
int main(int argc,char**argv){
    int j=argc==2?std::atoi(argv[1]):30;
    if(j<6 || j>31) return 2;
    const I n=I(1)<<j, words=n/64, block=512;
    std::vector<U> data(words+1);
    if(std::fread(&data[1],8,words,stdin)!=size_t(words) || std::getchar()!=EOF || std::ferror(stdin))return 3;
    std::vector<I> g;
    for(I k=1;;k++){
        I x=k*(3*k-1)/2;
        if(x>=n)break;
        g.push_back(x);
        if(x+k<n)g.push_back(x+k);
    }
    I bad=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:bad)
    for(I start=0;start<words;start+=block){
        const I size=std::min(block,words-start);
        U z[block];
        std::copy_n(&data[start+1],size,z);
        for(I d:g){
            I offset=start-d/64;
            if(offset<=-size) break;
            int r=d%64;
            I lo=std::max(I(0),-offset);
            if(r==0) {
                for(I k=lo;k<size;k++)z[k]^=data[offset+1+k];
            } else {
                for(I k=lo;k<size;k++)z[k]^=(data[offset+k]<<(64-r))^(data[offset+1+k]>>r);
            }
        }
        if(!start)z[0]^=U(1)<<63;
        for(I k=0;k<size;k++)bad+=z[k]!=0;
    }
    std::printf("coefficients=%lld nonzero_residual_words=%lld\n",(long long)n,(long long)bad);
    return bad?1:0;
}
