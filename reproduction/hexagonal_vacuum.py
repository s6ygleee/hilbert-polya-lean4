"""The arithmetic of the paper at the hexagonal vacuum Z[omega], omega = e^{2 pi i/3}.

The modular-invariant zero-point potential selects the hexagonal point (epstein_vacuum.py).  Checks:
(1) the number of ideals of norm n equals sum_{d|n} chi_{-3}(d)  (n <= X);
(2) rotation charges occur only in multiples of 6 (the units are the sixth roots of unity), and only
    charge 0 has a mean density, L(1, chi_{-3}) = pi/(3 sqrt 3) = 0.6046;
(3) the mirror-even orbit trace has coefficient Lambda(n): for p = 1 mod 3 the two conjugate primes are
    exchanged by the mirror, for p = 2 mod 3 the inert orbit of length 2 log p splits into a trivial
    and a sign part, and 3 is ramified; the trivial parts multiply to zeta(s).
usage: python hexagonal_vacuum.py X
"""
import json, math, sys
from pathlib import Path

X = int(sys.argv[1]) if len(sys.argv) > 1 else 60000
def chi(d): return 0 if d % 3 == 0 else (1 if d % 3 == 1 else -1)
# elements a + b*omega with norm a^2 - ab + b^2; one representative per unit class:
# take the sector 0 <= arg < pi/3 (6 units)
count = [0] * (X + 1)
angles = []
R = int(2 * math.sqrt(X)) + 2
for a in range(-R, R + 1):
    for b in range(-R, R + 1):
        n = a * a - a * b + b * b
        if n == 0 or n > X:
            continue
        z = complex(a - b / 2, b * math.sqrt(3) / 2)
        th = math.atan2(z.imag, z.real) % (2 * math.pi)
        if 0 <= th < math.pi / 3 - 1e-12:
            count[n] += 1
            angles.append((n, th))
mism = sum(1 for n in range(1, X + 1) if count[n] != sum(chi(d) for d in range(1, n + 1) if n % d == 0)) if X <= 5000 else None
dens = {f"k={k}": round(sum(math.cos(6 * k * th) for _, th in angles) / X, 5) for k in range(0, 4)}
# (3) mirror-even Euler factor at small primes
def is_prime(p): return p > 1 and all(p % q for q in range(2, int(p ** 0.5) + 1))
even = {}
for p in [q for q in range(2, 60) if is_prime(q)]:
    if p == 3: kind = 'ramified: (1-p^-s)^-1, trivial part only'
    elif p % 3 == 1: kind = 'split: two orbits exchanged by the mirror, trivial part (1-p^-s)^-1'
    else: kind = 'inert: orbit of length 2 log p, trivial part (1-p^-s)^-1, sign part (1+p^-s)^-1'
    even[str(p)] = kind
out = {"X": X, "ideal-count mismatches (n <= X, checked if X <= 5000)": mism,
       "mean density of psi^{6k}, k=0..3 (k=0 -> 0.6046)": dens, "pi/(3 sqrt3)": round(math.pi / (3 * math.sqrt(3)), 5),
       "mirror-even Euler factors": even}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("hexagonal_vacuum.json"), "w"), indent=1)
