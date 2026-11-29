"""Rotation holonomy of the similarity orbits of the square torus and its O(2) sectors.

A self-similar sublattice alpha Z[i] carries a scale N = |alpha|^2 and a rotation holonomy
4 arg(alpha) mod 2 pi, which is well defined because the units {1, i, -1, -i} (the rotations of
the point group D4) change arg(alpha) by multiples of pi/2.  Rotation charge m therefore occurs
only for m = 4k, and the charge-4k orbit sum is Hecke's L-function L(s, psi^{4k}) with
psi((alpha)) = (alpha/|alpha|)^4.
Checks:
 (1) mean of cos(4k arg pi) over Gaussian primes of norm <= X (Hecke equidistribution), k = 1..4;
 (2) sum_{N(a) <= X} psi^{4k}(a) / X for k = 0..3: only k = 0 has a mean density (the pole);
 (3) the normalized charge-4 coefficients at split primes, lambda(p) = 2 cos(4 arg pi), and the
     unnormalized coefficients a(p) = pi^4 + conj(pi)^4 of the weight-5 CM form;
 (4) mirror parity on charge 0: trivial part sum_{d|n} 1_{...} gives Lambda(n), sign part chi_{-4} Lambda(n)
     (already Proposition mirror); here we confirm that the trivial O(2) sector is the only
     sector with a pole by (2) together with L(1, chi_{-4}) = pi/4 finite.
usage: python rotation_sectors.py [X]
"""
import json, math, sys
from pathlib import Path

X = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
R = int(math.isqrt(X)) + 1

# ideals of Z[i] of norm <= X: representatives a + bi with a > 0, b >= 0 (one per unit class)
ideal_angles = []
for a in range(1, R + 1):
    for b in range(0, R + 1):
        n = a * a + b * b
        if n <= X:
            ideal_angles.append((n, math.atan2(b, a)))

def is_prime(n):
    if n < 2:
        return False
    for q in range(2, int(math.isqrt(n)) + 1):
        if n % q == 0:
            return False
    return True

# split Gaussian primes pi = a + bi with a > 0, b > 0, p = a^2 + b^2 = 1 mod 4 prime
split = [(n, th) for n, th in ideal_angles if n % 4 == 1 and is_prime(n) and 0 < th < math.pi / 2]

equi = {f"k={k}": round(sum(math.cos(4 * k * th) for _, th in split) / len(split), 5) for k in range(1, 5)}
density = {f"k={k}": round(sum(math.cos(4 * k * th) for _, th in ideal_angles) / X, 5) for k in range(0, 4)}
coeff = []
for n, th in sorted(split)[:6]:
    a, b = round(math.sqrt(n) * math.cos(th)), round(math.sqrt(n) * math.sin(th))
    z = complex(a, b) ** 4
    coeff.append({"p": n, "pi": f"{a}+{b}i", "lambda(p)=2cos(4arg pi)": round(2 * math.cos(4 * th), 6),
                  "a(p)=pi^4+conj^4": int(round(2 * z.real))})
out = {"X": X, "number of ideals": len(ideal_angles), "split primes": len(split),
       "(1) mean cos(4k arg pi) over split primes": equi,
       "(2) sum psi^{4k}(a) over N(a)<=X, divided by X (k=0 -> pi/4)": density,
       "pi/4": round(math.pi / 4, 5),
       "(3) charge-4 coefficients": coeff}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("rotation_sectors.json"), "w"), indent=1)
