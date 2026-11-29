"""candidate singular set of the Krein coefficient for the Weil accelerant.
Point masses of the accelerant at +-log n (Lambda(n) != 0) act on L^2(0,r) as restricted shifts.
A singular contribution to A(r) = Gamma_r(r,0) needs a chain 0 -> ... -> r of steps +-log n that stays
inside [0,r] (so it ends at its maximum).  Capped exact-rational search for endpoints r <= log 12.
"""
from fractions import Fraction as F
from math import log
import json
def lam(n):
    for p in range(2,n+1):
        if n%p==0:
            m=n
            while m%p==0: m//=p
            return m==1
    return False
R=F(12)
steps=[n for n in range(2,13) if lam(n)]
# states: (current point q, max so far); BFS on rationals in [1, R]
from collections import deque
seen=set(); ends=set()
dq=deque([(F(1),F(1))])
CAP=200000
truncated=False
while dq:
    q,mx=dq.popleft()
    if (q,mx) in seen: continue
    if len(seen)>=CAP:
        truncated=True
        break
    seen.add((q,mx))
    if q==mx and q>1: ends.add(q)
    for n in steps:
        for nq in (q*n, q/n):
            nm=max(mx,nq)
            if F(1)<=nq<=R and nm<=R:
                dq.append((nq,nm))
nonint=sorted(e for e in ends if e.denominator!=1)
out={"steps (Lambda(n)!=0, n<=12)":steps,
     "observed endpoints = path maxima, <=12":len(ends),
     "states explored":len(seen),
     "truncated at state cap":truncated,
     "integer endpoints":sorted(int(e) for e in ends if e.denominator==1),
     "smallest non-integer endpoints":[str(e) for e in nonint[:12]],
     "t = (1/2) log q of smallest observed non-integer":round(0.5*log(float(nonint[0])),6)}
print(json.dumps(out,indent=1)); json.dump(out,open("reach.json","w"),indent=1)
