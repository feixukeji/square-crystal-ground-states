#!/usr/bin/env python
"""Rigorous lower bound of mu_-(0) = lim_{k->0} (f^ - h^)(k) = F_m(0) for the bilayer certificates.
F_m(0) = [2 pi d erf(sqrt(pi) d) - 2 + 2 e^{-pi d^2}]  +  H_m(0; delta),  delta = d^2,
the first term being lim (V_L^ - W_L^)(y), y -> 0, which is increasing in d.
usage: python constants_bilayer.py cert.json interval_index [nsub]"""
import sys
import json
import argparse
sys.dont_write_bytecode = True
import certify_core as C
import verify_bilayer as VB
from flint import arb, fmpq, ctx

NSUB = 32


def main():
    ctx.prec = 128
    cert = json.load(open(sys.argv[1]))
    k = int(sys.argv[2])
    args = argparse.Namespace(nq=72)
    blocks, thx, thy, M = VB.build_blocks(cert, args)
    iv = cert["intervals"][k]
    dmin, dmax = C.Q_(iv["dmin"]), C.Q_(iv["dmax"])
    dc = (dmin * dmin + dmax * dmax) / 2
    w = (dmax * dmax - dmin * dmin) / 2
    J = int(iv["J"])
    VB.E.cache.clear()
    target = VB.TargetB(dc, w, thx, thy, J)
    pr = C.Problem(blocks, VB.COUPLING, VB.SIGMA, target, M, "100", "70", K=4, J=J, width=w)
    pr.interpolation(iv["free"], iv["coeffs"], {})
    H = pr.H_taylor("m", fmpq(0))
    out = None
    nsub = int(sys.argv[3]) if len(sys.argv) > 3 else NSUB
    for i in range(nsub):
        d0 = dmin + (dmax - dmin) * i / nsub
        d1 = dmin + (dmax - dmin) * (i + 1) / nsub
        lo, hi = d0 * d0 - dc, d1 * d1 - dc
        mid, rad = (lo + hi) / 2, (hi - lo) / 2
        # first order part is monotone: evaluate at the two ends, higher orders in modulus
        ends = []
        for x in (lo, hi):
            v = H[0][0] + arb(x) * H[1][0]
            for j in range(2, J + 1):
                v += arb(0, (H[j][0] * arb(x) ** j).abs_upper())
            ends.append(v.lower())
        a = arb(d0)
        t = 2 * C.PI * a * (C.PI.sqrt() * a).erf() - 2 + 2 * (-C.PI * a * a).exp()
        v = (t + ends[0].min(ends[1])).lower()
        out = v if out is None else out.min(v)
    print(f"RESULT {sys.argv[1].split('/')[-1]} interval {k}: d in [{iv['dmin']}, {iv['dmax']}]  mu_-(0) >= {out.str(8)}",
          flush=True)


main()
