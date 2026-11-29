"""interval certificate: Theorem 8.5 (213) fails at k=7 (outward-rounded Arb).

For ANY old vector x and collar vector f, the exact harmonic extension satisfies
    T_7[f] <= Q_8[(x, f)] = v^T M v,   v = (x, f),
where M is the outward-rounded matrix of the Weil form on the nested
physical basis. (213) with g_7 >= 1.878 would give g_7 <e,f>^2 <= T_7[f].
So the certificate is the strict interval inequality

    P := 1.878 * <e,f>^2 - v^T M v  > 0.

v is a fixed exact vector (rounded midpoint proposal); only M carries intervals.
e = sign(y)/sqrt(2w) on the collar ("constant" ground-line reading), for which
<e, collar_mode_n> = sqrt(2)(1-(-1)^n)/(pi n) exactly.
"""

import importlib.util
import json
import sys
from pathlib import Path

from flint import arb, arb_mat, ctx

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "ipc", HERE / "interval_collar.py"
)
ipc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ipc)

n_old = int(sys.argv[1]) if len(sys.argv) > 1 else 8
n_col = int(sys.argv[2]) if len(sys.argv) > 2 else 4
digits = int(sys.argv[3]) if len(sys.argv) > 3 else 40
ctx.dps = digits

asm = ipc.PhysicalIntervalAssembler(8, arb(7).log() / 2, n_old, n_col, digits)
M = asm.matrix(asm.old + asm.collar)
n = n_old + n_col


def exact_mid(value):
    return arb(value.mid())


# midpoint proposal: f = T^{-1} c, x = -C^{-1} B f (any choice is valid for the bound)
Mm = arb_mat(n, n)
for i in range(n):
    for j in range(n):
        Mm[i, j] = exact_mid(M[i, j])
C = arb_mat(n_old, n_old)
B = arb_mat(n_old, n_col)
D = arb_mat(n_col, n_col)
for i in range(n_old):
    for j in range(n_old):
        C[i, j] = Mm[i, j]
    for j in range(n_col):
        B[i, j] = Mm[i, n_old + j]
for i in range(n_col):
    for j in range(n_col):
        D[i, j] = Mm[n_old + i, n_old + j]
T = D - B.transpose() * C.solve(B)
c = arb_mat(n_col, 1)
for k in range(1, n_col + 1):
    c[k - 1, 0] = arb(2).sqrt() * (1 - (-1) ** k) / (arb.pi() * k)
f = T.solve(c)
x = -(C.solve(B * f))

v = arb_mat(n, 1)
for i in range(n_old):
    v[i, 0] = exact_mid(x[i, 0])
for i in range(n_col):
    v[n_old + i, 0] = exact_mid(f[i, 0])

U = (v.transpose() * M * v)[0, 0]  # rigorous enclosure of Q_8[(x,f)] >= T_7[f]
inner = sum((c[i, 0] * v[n_old + i, 0] for i in range(n_col)), arb(0))
P = arb("1.878") * inner ** 2 - U
ratio = arb("1.878") * inner ** 2 / U

result = {
    "scope": "outward-rounded; k=7; constant ground-line reading of e_7; g_7>=1.878 from paper",
    "old": n_old, "collar": n_col, "digits": digits,
    "upper_T7_value": str(U), "g_inner_sq": str(arb("1.878") * inner ** 2),
    "P": str(P), "ratio_lower": str(ratio.lower()),
    "CERTIFIED_213_FALSE": bool(P.lower() > 0),
}
print(json.dumps(result, indent=2))
(HERE / f"interval_o{n_old}_c{n_col}.json").write_text(json.dumps(result, indent=2), encoding="utf-8")
