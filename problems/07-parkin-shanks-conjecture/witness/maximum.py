"""Independent maximum certificate via monotone interval bounds, Python + NumPy."""
import numpy as np
import sys

data=np.memmap(sys.argv[1],dtype=np.uint64,mode='r')
if data.size != 1<<25:
    raise ValueError("expected 2^31 bits")

def energies(k):
    s=f=0
    for j in range(0,data.size,k//64):
        x=np.unpackbits(data[j:j+k//64].astype('>u8').view('u1'))
        bias=np.cumsum(1-2*x.astype(np.int8),dtype=np.int64)+s
        limit=max(abs(int(bias.min())),abs(int(bias.max())))
        if f+k*limit**2>=2**63:
            raise ArithmeticError("int64 overflow risk")
        out=np.cumsum(bias*bias,dtype=np.int64)+f
        s,f=int(bias[-1]),int(out[-1])
        yield out

p,q=66129568906495229,11346156286766643
hits=[]
tests=0
def certify(lo,hi):
    global tests
    tests+=1
    # On [lo,hi] the left side is nondecreasing, as is the right.
    left=q*int(b[hi])
    right=4*q*int(a[lo])+p*(start+lo)**2
    if left<right:
        return
    if lo==hi:
        if left>right:
            raise ArithmeticError(start+lo)
        hits.append((start+lo,int(a[lo]),int(b[lo])))
        return
    mid=(lo+hi)//2
    certify(lo,mid)
    certify(mid+1,hi)

size=1<<18
start=1
for full,a in zip(energies(2*size),energies(size)):
    b=full[1::2]
    certify(0,size-1)
    start+=size
if start!=1+(1<<30) or [n for n,_,_ in hits]!=[553485519]:
    raise ArithmeticError((start,hits))
print("checked N=1..",start-1,"interval tests",tests)
print("unique equality (N, F(N), F(2N))",hits)
