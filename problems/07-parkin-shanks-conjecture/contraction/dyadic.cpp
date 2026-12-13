// g++ -std=c++17 -O3 -march=native dyadic.cpp -o /tmp/dyadic
// /tmp/dyadic 26
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U = std::uint64_t;
using Big = __uint128_t;
using Bits = std::vector<U>;

std::string decimal(Big v) {
    std::string s;
    do {s.push_back(char('0'+v%10)); v/=10;} while (v);
    std::reverse(s.begin(),s.end());
    return s;
}

unsigned bit(const Bits &a, U i) {return (a[i>>6]>>(i&63))&1;}

// XOR the first N bits of a shifted series. The last partial word is masked later.
void shift(Bits &dst, const Bits &src, U by) {
    const U w=by>>6, b=by&63, count=dst.size()-w;
    if (b==0) {
        for (U i=0;i<count;++i) dst[i+w]^=src[i];
        return;
    }
    dst[w]^=src[0]<<b;
    for (U i=1;i<count;++i)
        dst[i+w]^=(src[i]<<b) ^ (src[i-1]>>(64-b));
}

// Over F2, P(q) = [sum q^(k(k+1)/2)] P(q^4) by Jacobi's identity.
Bits partitions(U n) {
    if (n==1) return Bits{1};
    U m=(n+3)/4;
    Bits p=partitions(m), dilated((n+63)/64), result((n+63)/64);
    for (U i=0;i<m;++i) dilated[i>>4]|=U(bit(p,i))<<((4*i)&63);
    for (U k=0;k*(k+1)/2<n;++k) shift(result,dilated,k*(k+1)/2);
    if (n%64) result.back()&=(U(1)<<(n%64))-1;
    return result;
}

// E(q)P(q) = 1 verifies every computed bit independently via Euler's theorem.
bool inverse_check(const Bits &p,U n) {
    Bits test=p;
    for (U k=1;k*(3*k-1)/2<n;++k) {
        shift(test,p,k*(3*k-1)/2);
        if (k*(3*k+1)/2<n) shift(test,p,k*(3*k+1)/2);
    }
    if (n%64) test.back()&=(U(1)<<(n%64))-1;
    test[0]^=1;
    return std::all_of(test.begin(),test.end(),[](U x){return x==0;});
}

int main(int argc,char **argv) {
    int j=(argc==2)?std::stoi(argv[1]):24;
    if (j<1 || j>30) return 2;
    U limit=U(1)<<j;
    Bits p=partitions(limit);
    if (!inverse_check(p,limit)) return 1;
    std::cout<<"# Euler inverse check passed for all "<<limit<<" coefficients\n";
    std::cout<<"N signed_bias prefix_energy normalized_increase\n";
    std::int64_t s=0;
    Big f=0, prior=0;
    for (U n=1;n<=limit;++n) {
        s+=1-2*int(bit(p,n-1));
        f+=Big(s*s);
        if ((n&(n-1))==0) {
            std::cout<<n<<" "<<s<<" "<<decimal(f)<<" "
                     <<(n==1?"-":(f>8*prior?"yes":"no"))<<"\n";
            prior=f;
        }
    }
}
