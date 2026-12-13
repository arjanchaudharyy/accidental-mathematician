"""Exhaustive prefix test for ties or improvements at budget 2.
For N>=51 a flipped competitor is impossible since m>=6 and
m^2 > 2m+1+2(2m-1), using flip_exact at m-1 with N >= g_m.
Every other competing reduced mask is E XOR (E shifted by d),
0<d<N. We exclude d=0 since E has constant coefficient 1.
"""
from math import isqrt
def sweep(limit=100000):
    pent = sorted({x for i in range(isqrt(limit)+1)
                   for x in (i*(3*i-1)//2,i*(3*i+1)//2) if x<limit})
    points = set(pent)
    changes = [0]*(limit+2)
    steps = 0
    for d in range(1,limit):
        score = 0
        for i,x in enumerate(pent):
            if d+x >= limit:
                break
            steps += 1
            score += -1 if d+x in points else 1
            # The score is the change in the number of delays. It is
            # constant through the prefix ending just before the next hit.
            if score <= 0:
                end = min(limit,d+pent[i+1]) if i+1<len(pent) else limit
                changes[d+x+1] += 1
                changes[end+1] -= 1
    rivals = last = failures = 0
    disagreements = []
    for n in range(1,limit+1):
        rivals += changes[n]
        if n-1 in points:
            last = n-1
        if n >= 51:
            failures += rivals>0
            if (rivals>0) != (n-last<=2):
                disagreements.append(n)
    print('tested N=51..',limit,'score updates',steps,'exceptional lengths',failures)
    print('disagreements with first-two rule',disagreements)
if __name__=='__main__':
    sweep()
