// Independent mod-2 partition witness check using Euler's pentagonal theorem.
// Compile g++ -O3 -fopenmp -march=native -std=c++17 euler.cpp -o euler
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
using U = uint64_t;
using Bits = vector<U>;
vector<U> pentagons(U n) {
    vector<U> v{0};
    for(U j = 1; ; ++j) {
        U t = j*(3*j-1)/2;
        if(t>n) break;
        v.push_back(t);
        if(t+j<=n) v.push_back(t+j);
    }
    return v;
}
U spread(U x) {
    x=(x|(x<<16))&0x0000FFFF0000FFFFULL;
    x=(x|(x<<8)) &0x00FF00FF00FF00FFULL;
    x=(x|(x<<4)) &0x0F0F0F0F0F0F0F0FULL;
    x=(x|(x<<2)) &0x3333333333333333ULL;
    x=(x|(x<<1)) &0x5555555555555555ULL;
    return x;
}
Bits compute(U n) {
    if(!n) return {1};
    Bits x=compute(n/2);
    U count=x.size();
    vector<U> offsets[2];
    for(U g:pentagons(n)) offsets[g%2].push_back(g/2);
    Bits result(2*count);
    const U block = 2048;
    #pragma omp parallel for num_threads(3) schedule(dynamic)
    for(U i=0;i<count;i+=block) {
        const U top=min(count,i+block);
        array<array<U,block>,2> y{};
        for(U r=0;r<2;++r) {
            for(U k:offsets[r]) {
                const U b=k/64, t=k%64;
                if(b>=top) break;
                if(b>=i) y[r][b-i]^=x[0]<<t;
                U lo=max(i,b+1);
                if(!t) {
                    #pragma omp simd
                    for(U j=lo;j<top;++j) y[r][j-i]^=x[j-b];
                } else {
                    #pragma omp simd
                    for(U j=lo;j<top;++j)
                        y[r][j-i]^=(x[j-b]<<t)^(x[j-b-1]>>(64-t));
                }
            }
        }
        for(U j=i;j<top;++j) {
            U a=y[0][j-i],b=y[1][j-i];
            result[j*2]=spread(uint32_t(a))^(spread(uint32_t(b))<<1);
            result[j*2+1]=spread(a>>32)^(spread(b>>32)<<1);
        }
    }
    result.resize(n/64+1);
    result.back() &= ~U(0)>>(63-n%64);
    return result;
}
int main() {
    const U m=207968750,r=94452474;
    auto x=compute((m*10+r)/2);
    for(U k=0;k<=10;k++) {
        U n=m*k+r,p=0;
        for(U j:pentagons(n)) {
            if((n-j)%2) continue;
            U index=(n-j)/2;
            p^=(x[index/64]>>(index%64))&1;
        }
        cout<<k<<" "<<n<<" "<<p<<" "<<p*(m/2)<<endl;
        if(p!=(k==10)) return 1;
    }
}
