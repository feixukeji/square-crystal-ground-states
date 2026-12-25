#!/usr/bin/env python
"""Certification of the auxiliary functions for Theorem A (two-component lowest Landau level).

usage: python verify_lll.py certificates/lll_alpha_0495.json

For every coupling alpha listed in the certificate the program proves that there are radial
functions phi, m with phi^ = -phi, m >= 0,
    lambda_-(x) = (1+alpha) w - (phi + m^)/2 >= 0,   lambda_+(x) = (1-alpha) w - (phi - m^)/2 >= 0,
w = e^{-pi |x|^2}, with equality exactly on the node sets, and 2 lambda_-(0) = E_sq(alpha).
In the code, F_e, F_o, F_h are the sign functions:
    lambda_- = e^{-pi theta s} F_e / 2,  lambda_+ = e^{-pi theta s} F_o / 2,  m = e^{-pi theta s} F_h,  s = |x|^2.
"""
import argparse
import json
import sys
from flint import arb, fmpq
from certify_core import (Block, Problem, Rejected, require, log, Q_, fl, PI, fact, up)


class TargetA:
    """g_e = 2(1+alpha) e^{-r s},  g_o = 2(1-alpha) e^{-r s},  g_h = 0,  r = pi (1-theta)"""
    has_param = False

    def __init__(self, alpha, theta):
        self.r = PI * (1 - arb(theta))
        self.amp = {"e": 2 * (1 + arb(alpha)), "o": 2 * (1 - arb(alpha)), "h": arb(0)}
        for v in self.amp.values():
            require(v >= 0, "alpha out of range")

    def taylor(self, a, c, order, j):
        t = self.amp[a] * (-self.r * arb(c)).exp()
        out = []
        for k in range(order + 1):
            out.append(t)
            t = t * (-self.r) / (k + 1)
        return out

    def deriv_sup(self, a, c, rho, m):
        lo = (arb(c) - arb(rho)).lower()
        return self.amp[a] * self.r ** m * (-self.r * lo).exp()

    def param_rem(self, a, c, rho, m):
        return arb(0)

    def jet_tail(self, a, Ba, M):
        """sum over nodes n > M of |(J g)_n|"""
        om_min = None
        ga_max = arb(0)
        for r in Ba.R:
            om, ga = Ba.cst[r]
            om_min = om.lower() if om_min is None else om_min.min(om.lower())
            ga_max = ga_max.max(up(ga))
        first = (-self.r * M).exp() / (1 - (-self.r * arb(Ba.mingap)).exp())
        return self.amp[a] * (1 + ga_max + self.r) / om_min * first

    def sup_second_tail(self, a, s_lo):
        return self.amp[a] * self.r ** 2 * (-self.r * s_lo).exp()

    def singular(self, a):
        return None


def sums_of_two_squares(limit):
    out = set()
    i = 0
    while i * i <= limit:
        j = 0
        while i * i + j * j <= limit:
            out.add(i * i + j * j)
            j += 1
        i += 1
    return out


def check_covering(blocks, limit=4000):
    """the node sets contain every squared length which the square states occupy"""
    s2 = sums_of_two_squares(limit)
    for n in sorted(s2):
        if n == 0:
            continue
        b = "e" if n % 2 == 0 else "o"
        require(blocks[b].residue(fmpq(n)) is not None, f"norm {n} missing from node set {b}")
    for i in range(0, 60):
        for j in range(0, 60):
            n = fmpq((2 * i + 1) ** 2 + (2 * j + 1) ** 2, 4)
            require(blocks["h"].residue(n) is not None, f"half-shifted norm {n} missing from node set h")


def verify_endpoint(cert, ep, args):
    alpha = Q_(ep["alpha"])
    theta = Q_(cert["theta"])
    M = int(cert["M"])
    require(M >= 80, "M too small")
    log(f"==== alpha = {alpha}  theta = {theta}  M = {M}")
    blocks = {}
    for name in ("e", "o", "h"):
        d = cert["blocks"][name]
        blocks[name] = Block(name, d["P"], d["R"], d["free_nodes"], theta, theta, M, args.nq, fmpq(1, 8))
        Bb = blocks[name]
        log(f"block {name}: P={Bb.P} |R|={Bb.k} tau={Bb.tau} nodes={len(Bb.nodes)} points={Bb.NT} Nq={Bb.Nq} "
            f"lambda_max={Bb.lmax.str(4)} z_max={Bb.zmax.str(4)} q_min={Bb.qmin.str(4)} kappa={Bb.kappa.str(4)}")
    check_covering(blocks)
    half = fmpq(1, 2)
    coupling = {"e": {"h": fmpq(-1), "e": half, "o": half},
                "o": {"h": fmpq(1), "e": half, "o": half},
                "h": {"e": half, "o": -half}}
    sigma = {"e": -1, "o": -1, "h": 1}
    target = TargetA(alpha, theta)
    pr = Problem(blocks, coupling, sigma, target, M, args.sstar, args.nlow, K=args.K)
    pr.interpolation([ep["free"]], [ep["coeffs"]])
    # consistency with complementary slackness:  F_e(0) = 2 lambda_-(0) = E_sq(alpha)
    F0 = pr.F_taylor("e", fmpq(0))[0][0]
    th3sq = PI.sqrt() / arb(fmpq(3, 4)).gamma() ** 2
    Esq = 2 * th3sq * (1 + arb(alpha) / arb(2).sqrt())
    log(f"bound F_e(0) = {F0.str(25)}")
    log(f"E_sq(alpha)  = {Esq.str(25)}")
    require(F0.overlaps(Esq) and F0.rad() < 1e-6, "bound does not match the square lattice energy")
    for a in ("e", "o", "h"):
        stats = dict(nodes=0, cells=0, minnode=None, mincell=None)
        pr.positivity(a, 0, stats)
        log(f"F_{a}: {stats['nodes']} node cells (min F'' >= {stats['minnode'][0].str(4)} at s={stats['minnode'][1]}), "
            f"{stats['cells']} other cells (min F >= {stats['mincell'][0].str(4)} at s={stats['mincell'][1]:.4f})")
        tm = pr.tail(a)
        # F_a(s) >= c_a min(1, dist(s, N_a)^2) for all s >= 0 (stability estimate)
        c_a = (stats["minnode"][0] / 2).min(stats["mincell"][0]).min(tm)
        log(f"F_{a}(s) >= {c_a.lower().str(5)} * min(1, dist(s, N_{a})^2) for all s >= 0")
    log(f"alpha = {alpha}: all sign conditions certified")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--K", type=int, default=20)
    ap.add_argument("--nq", type=int, default=72)
    ap.add_argument("--sstar", default="60")
    ap.add_argument("--nlow", default="40")
    args = ap.parse_args(argv)
    cert = json.load(open(args.cert))
    require(cert["problem"] == "lll", "wrong certificate type")
    try:
        for ep in cert["endpoints"]:
            verify_endpoint(cert, ep, args)
    except Rejected as e:
        print("VERIFICATION FAILED:", e)
        return 1
    alphas = sorted((Q_(ep["alpha"]) for ep in cert["endpoints"]), key=fl)
    print(f"ALL CHECKS PASSED: the certificate inequalities hold for every alpha in [{alphas[0]}, {alphas[-1]}]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
