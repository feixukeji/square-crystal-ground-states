#!/usr/bin/env python
"""Rigorous constants for the LLL problem (used for unequal masses and for the harmonic trap).
For every coupling alpha of the given certificates, with s = |xi|^2, h_e = 2 lambda_- e^{pi s},
h_o = 2 lambda_+ e^{pi s}  (so h_a(s) = e^{pi (1-theta) s} F_a(s)):
   E_sq = h_e(0),   lambda_+(0) = F_o(0)/2,
   h_e(s) >= h_e(0) (1 - C_e s)  and  h_o(s) >= h_o(0) (1 - C_o s)   for 0 <= s <= 1/2.
usage: python constants_lll.py cert.json [...]"""
import sys
import json
sys.dont_write_bytecode = True
import certify_core as C
from problems import problem_lll
from flint import arb, fmpq

S0 = fmpq(1, 2)


def lin_lower(pr, a, theta, Ccur, ncell=64):
    """certify h_a(s) >= h_a(0)(1 - Ccur s) on [0, S0]:  G(s) = h(s) - h(0) + h(0) C s >= 0 because G(0) = 0 and G' > 0 on every cell"""
    r = C.PI * (1 - arb(theta))
    h0 = pr.F_taylor(a, fmpq(0))[0][0]
    K = pr.K
    for i in range(ncell):
        lo, hi = S0 * i / ncell, S0 * (i + 1) / ncell
        c, rho = (lo + hi) / 2, (hi - lo) / 2
        f = pr.F_taylor(a, c)[0]
        s = arb(c) + arb(0, arb(rho))
        x = arb(0, arb(rho))
        rem = pr.remainder(a, c, rho, K + 1)
        pw = [arb(1)]
        for k in range(K + 1):
            pw.append(pw[-1] * x)
        F = sum((f[k] * pw[k] for k in range(K + 1)), arb(0))
        F += arb(0, (rem * arb(rho) ** (K + 1) / C.fact(K + 1)).abs_upper())
        dF = sum((k * f[k] * pw[k - 1] for k in range(1, K + 1)), arb(0))
        dF += arb(0, (rem * arb(rho) ** K / C.fact(K)).abs_upper())
        dG = (r * s).exp() * (r * F + dF) + h0 * arb(Ccur)
        if not dG > 0:
            return False, h0
    return True, h0


for path in sys.argv[1:]:
    cert = json.load(open(path))
    for ep in cert["endpoints"]:
        pr, alpha, theta = problem_lll(cert, ep)
        out = {}
        for a in ("e", "o"):
            for Ccur in (fmpq(0), fmpq(1, 10), fmpq(1, 4), fmpq(1, 2), fmpq(1), fmpq(3, 2), fmpq(2), fmpq(3), fmpq(4), fmpq(6)):
                ok, h0 = lin_lower(pr, a, theta, Ccur)
                if ok:
                    break
            C.require(ok, f"no linear lower bound for h_{a}")
            out[a] = (h0, Ccur)
        th3sq = C.PI.sqrt() / arb(fmpq(3, 4)).gamma() ** 2
        lam0 = out["o"][0] / 2
        up_ = th3sq * (1 - arb(alpha) / arb(2).sqrt())
        print(f"RESULT alpha={alpha}: E_sq={out['e'][0].str(12)}  lambda_+(0)={lam0.str(10)}  "
              f"[square-pair value theta3^2(1-alpha/sqrt2)={up_.str(10)}]  C_e={out['e'][1]}  C_o={out['o'][1]}  (S0={S0})",
              flush=True)
