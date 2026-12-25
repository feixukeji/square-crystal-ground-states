#!/usr/bin/env python
"""Rigorous lower bound of mu_-(0) = F_m(0) over each box of a screened-bilayer certificate.
F_m(0) = [G(beta,0) - G(beta,delta)] + H_m(0; delta, beta); the bracket decreases in beta, increases in delta.
usage: python constants_screened.py cert.json [n_sub]"""
import sys
import json
sys.dont_write_bytecode = True
import certify_core as C
import verify_screened as V
from flint import arb, fmpq, ctx


def main():
    ctx.prec = 128
    cert = json.load(open(sys.argv[1]))
    ns = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    blocks, thx, thy, M = V.build_blocks(cert)
    for bx in cert["boxes"]:
        V.E.cache.clear()
        pr, tg, (dmin, dmax, bmin, bmax, dc, bc) = V.make_problem(cert, bx, blocks, thx, thy, M, K=2)
        pr.interpolation(bx["free"], bx["coeffs"], {})
        H = pr.H_taylor("m", fmpq(0))
        low = None
        for i in range(ns):
            d0 = dmin + (dmax - dmin) * i / ns
            d1 = dmin + (dmax - dmin) * (i + 1) / ns
            x0, x1 = d0 * d0 - dc, d1 * d1 - dc
            x = arb((x0 + x1) / 2, arb((x1 - x0) / 2))
            for j in range(ns):
                b0 = bmin + (bmax - bmin) * j / ns
                b1 = bmin + (bmax - bmin) * (j + 1) / ns
                y = arb((b0 + b1) / 2 - bc, arb((b1 - b0) / 2))
                h = sum((H[p][0] * x ** o[0] * y ** o[1] if o != (0, 0) else H[p][0]
                         for p, o in enumerate(pr.orders)), arb(0))
                t = V.Eh(b1, 0) - V.Mm(b1, d0 * d0, 0)
                v = (t + h).lower()
                low = v if low is None else low.min(v)
        print(f"RESULT {sys.argv[1].split('/')[-1]}: d in [{dmin}, {dmax}], beta in [{bmin}, {bmax}]  mu_-(0) >= {low.str(6)}",
              flush=True)


main()
