"""R1 explicit theorem for all L >= 3 (Arb, outward rounded).

Part A (L >= L1): analytic majorant (R1_derivation.md, E6):
  ln lambda(L) <= -L' T [2 r' ln(1/r') - Astar(q, rho)] + P(L),  T = exp(kappa L'),
  M = floor(r L' T), q = kappa/pi, rho = r - delta.
Part B (3 <= L <= L1): lambda is non-increasing in L, so the certified grid values
  of R1_check_grid.jsonl at L_k cover [L_k, L_{k+1}].
Target: ln lambda(L) <= -c L exp(kappa L) for all L >= 3.
usage: python R1_analytic.py kappa r c L1
"""
import json, sys
from flint import arb, ctx

ctx.prec = 128
ETA = arb(1) / 100
LN2PI = (2 * arb.pi()).log()


def g(s):
    if s == 1:
        return 2 * arb(2).log()
    return (1 + s) * (1 + s).log() - (s - 1) * (s - 1).log()


def astar_upper(q, rho, S=arb(10) ** 6, n1=4000, n2=4000):
    """rigorous upper bound of sup_{s>=1} q g(s) - 2 rho ln s (g increasing)."""
    pts = [arb(1)]
    # fine geometric grid in s-1 on (1e-12, 1], then geometric in s on [2, S]
    for i in range(n1 + 1):
        pts.append(1 + arb(10) ** (-12 + 12 * arb(i) / n1))
    for i in range(1, n2 + 1):
        pts.append(2 * (S / 2) ** (arb(i) / n2))
    best = None
    for a, b in zip(pts[:-1], pts[1:]):
        v = q * g(b) - 2 * rho * a.log()
        best = v if best is None or v.upper() > best.upper() else best
    far = 2 * q - 2 * (rho - q) * S.log()          # s >= S, g(s) <= 2 + 2 ln s
    return max(best.upper(), far.upper())


def e_of(T):
    return arb("0.12") * T.log() + arb("0.3") * T.log().log() + 10


def part_A(kappa, r, c, L):
    """bound at a single L; returns (ln lambda upper, -c L e^{kappa L}, ok)."""
    L = arb(L)
    Lp = L - 2 * ETA
    T = (kappa * Lp).exp()
    M = int(float((r * Lp * T).mid().str(40, radius=False)))
    M -= 1                                           # safe floor
    rp = arb(M) / (Lp * T)
    eT = e_of(T)
    lE = T.log() - LN2PI - 1                         # ell_e
    q = lE / (arb.pi() * Lp)
    assert q < kappa / arb.pi()
    N0T = T / (2 * arb.pi()) * lE + arb(7) / 8
    assert M > 2 * (N0T + eT) + 4
    cb = 2 * (arb("1.75") + 2 * eT)
    rho = rp - (2 + cb) / (2 * T * Lp)
    A = astar_upper(kappa / arb.pi(), rho)
    main = -Lp * T * (2 * rp * (1 / rp).log() - A)
    ca = 4 * rp * Lp + cb * (T / 14).log() + 4 * eT * (T / 2).log() + Lp ** 2 / (4 * M) + ETA
    lc0 = arb(2).log() + arb("0.2") + arb.pi().log() + 2 * Lp ** 2 / (5 * M) - 2 * ETA.cos().log()
    sig = (T * (T.log() - LN2PI + 1) / (2 * arb.pi()) + 2 * eT + arb("0.21")).log()
    ub = main + ca + lc0 + sig
    tgt = -c * L * (kappa * L).exp()
    return ub, tgt, bool(ub.upper() < tgt.lower()), float(A)


if __name__ == "__main__":
    kappa, r, c, L1 = arb(sys.argv[1]), arb(sys.argv[2]), arb(sys.argv[3]), sys.argv[4]
    # Part A at L1 and a few larger L (monotonicity of the gap argued in R1_derivation.md E6)
    for L in [L1, str(float(L1) + 2), str(float(L1) + 5), str(float(L1) + 10)]:
        ub, tgt, ok, A = part_A(kappa, r, c, L)
        print(json.dumps({"part": "A", "L": L, "ub": ub.str(10), "target": tgt.str(10),
                          "Astar": A, "ok": ok}), flush=True)
    # Part B: grid chain
    rows = [json.loads(l) for l in open("R1_check_grid.jsonl")]
    rows.sort(key=lambda d: float(d["L"]))
    allok = True
    for a, b in zip(rows, rows[1:] + [{"L": L1}]):
        La, Lb = arb(a["L"]), arb(b["L"])
        tgt = -c * Lb * (kappa * Lb).exp()
        ok = a["cert_upper"] < float(tgt.lower()) and float(Lb.upper()) >= float(La.lower())
        allok &= ok
        print(json.dumps({"part": "B", "cell": [a["L"], b["L"]], "cert": a["cert_upper"],
                          "need": float(tgt.lower()), "ok": ok}), flush=True)
    print(json.dumps({"grid_chain_ok": allok}))


def part_C(kappa, r, c, L1):
    """uniform argument for all L >= L1 (R1_derivation.md, E6)."""
    L1 = arb(L1)
    Lp = L1 - 2 * ETA
    T1 = (kappa * Lp).exp()
    e1 = e_of(T1)
    delta = 2 / (Lp * T1) + (2 + 2 * (arb("1.75") + 2 * e1)) / (2 * T1 * Lp)
    # delta(L) is decreasing in L; r' in [r - delta, r]; x ln(1/x) concave -> endpoints
    lo = r - delta
    ent = min((2 * x * (1 / x).log()).lower() for x in (lo, r))
    alpha = arb(ent) - arb(astar_upper(kappa / arb.pi(), lo))
    # P(L) <= C L^2 for L >= L1, with e(T)/L <= E1 (each piece non-increasing in L)
    E1 = arb("0.12") * kappa + arb("0.3") * (kappa * L1).log() / L1 + 10 / L1
    C = (4 * r / L1 + 2 * (arb("1.75") / L1 + 2 * E1) * kappa + 4 * E1 * kappa
         + (kappa + arb("0.2")) / L1 + arb("3.2") / L1 ** 2)
    # need: alpha e^{-2 eta kappa} (1 - 2eta/L) L e^{kappa L} - C L^2 >= c L e^{kappa L}
    gap = alpha * (-2 * ETA * kappa).exp() * (1 - 2 * ETA / L1) - c
    lhs = gap * (kappa * L1).exp() / L1               # e^{kappa L}/L increasing for L >= 1/kappa
    return {"alpha_min": float(alpha.lower()), "C": float(C.upper()), "gap": float(gap.lower()),
            "ok": bool(gap.lower() > 0 and lhs.lower() > C.upper())}


if __name__ == "__main__":
    print(json.dumps({"part": "C", **part_C(kappa, r, c, L1)}))
