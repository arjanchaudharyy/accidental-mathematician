// Exact GF(2) computation in residue classes. See README.md.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using U=std::uint64_t;
using W=__uint128_t;
using Bits=std::vector<U>;
std::string dec(W x){
    std::string s;
    do {s+=char('0'+x%10); x/=10;} while(x);
    std::reverse(s.begin(),s.end());
    return s;
}
unsigned bit(const Bits& a,U i){return (a[i/64]>>(i%64))&1;}

// For a section r mod B, the contribution of g is P(q) shifted
// by floor(g/B) if g mod B = r, and zero otherwise.
Bits expand(const Bits& p,U n,unsigned B) {
    std::vector<Bits> shifts(B);
    auto add=[&](U g){if(g<n)shifts[g%B].push_back(g/B);};
    if(B==4) {
        for(U k=0;k*(k+1)/2<n;k++) add(k*(k+1)/2);
    } else {
        add(0);
        for(U k=1;k*(3*k-1)/2<n;k++) {
            add(k*(3*k-1)/2); add(k*(3*k+1)/2);
        }
    }
    const U words=p.size(), tile=512;
    std::vector<Bits> out(B,Bits(words,0));
    const U tiles=(words+tile-1)/tile;
    #pragma omp parallel for schedule(dynamic,1)
    for(U job=0;job<B*tiles;job++) {
        const unsigned r=job%B;
        const U lo=(job/B)*tile,hi=std::min(lo+tile,words);
        U* __restrict__ dst=out[r].data();
        for(U g:shifts[r]) {
            U w=g/64,b=g%64;
            if(w>=hi)break;
            U i=std::max(w,lo);
            if(!b){
                for(;i<hi;i++)dst[i]^=p[i-w];
            } else {
                if(i==w) {dst[i]^=p[0]<<b; ++i;}
                for(;i<hi;i++)dst[i]^=(p[i-w]<<b)^(p[i-w-1]>>(64-b));
            }
        }
    }
    Bits res((n+63)/64,0);
    for(U i=0;i<n;i++)res[i/64]|=U(bit(out[i%B],i/B))<<(i%64);
    return res;
}
int main(int argc,char**argv){
    int j=(argc==2)?std::stoi(argv[1]):26;
    if(j<1||j>30)return 2;
    U N=U(1)<<j;
    std::vector<Bits> history{Bits{1}};
    for(U n=2;n<=N;n*=2) {
        Bits p=expand(history.back(),n,2);
        Bits q=expand(history[history.size()>=2?history.size()-2:0],n,4);
        if(p!=q || !bit(p,0)){std::cerr<<"mismatch "<<n<<"\n";return 1;}
        if(history.size()==2) history.erase(history.begin());
        history.push_back(std::move(p));
        if(n>=1<<22)std::cerr<<"checked "<<n<<std::endl;
    }
    std::cout<<"N signed_bias prefix_energy normalized_increase\n";
    W f=0,prior=0;
    std::int64_t s=0;
    for(U i=0;i<N;i++) {
        s+=1-2*int(bit(history.back(),i));
        f+=W(s*s);
        if(((i+1)&i)==0) {
            std::cout<<i+1<<" "<<s<<" "<<dec(f)<<" "<<(i==0?"-":f>8*prior?"yes":"no")<<'\n';
            prior=f;
        }
    }
}
