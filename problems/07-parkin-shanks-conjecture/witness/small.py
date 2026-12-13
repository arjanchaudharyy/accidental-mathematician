"""Independent short check of the certificate on page one. Python 3."""
w = 0x313b56962fabb64aa5e15ef26fddf1e9f76e63376b9579c508acc8b48bfae33b8b17b1afb219770fb
v = w
for j in range(322, 0, -1):
    v ^= v << j
if v % (1 << 322) != 1:
    raise ArithmeticError("Euler product mismatch")
p = [1] + [0]*321
for j in range(1, 322):
    for i in range(j, 322):
        p[i] += p[i-j]
if sum((x%2)<<i for i,x in enumerate(p)) != w:
    raise ArithmeticError("partition counts mismatch")
F = [0]
s = 0
for x in p:
    s += 1 - 2*(x%2)
    F.append(F[-1]+s*s)
for c, expected in [(4,149), (5,161)]:
    n = next(i for i in range(1,162) if F[2*i]>4*F[i]+c*i*i)
    if n != expected:
        raise ArithmeticError((c,n))
    print(c,n,F[n],F[2*n],F[2*n]-4*F[n]-c*n*n)
