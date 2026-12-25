#!/usr/bin/env python
"""Certification of the auxiliary functions for the screened (Yukawa) bilayer.

usage: python verify_screened.py certificates/screened_box01.json

V(r) = e^{-kappa r}/r,  W(r) = e^{-kappa sqrt(r^2+d^2)}/sqrt(r^2+d^2),  delta = d^2,  beta = kappa^2/(4 pi^2).
With G(y, delta) = int_1^oo w^{-1/2} e^{-pi y w - pi delta/w} dw one has (Ewald splitting at tau = pi)
   V_S(s) = G(s, beta),  W_S(s) = G(s+delta, beta),  V_L^(y) = G(y+beta, 0),  W_L^(y) = G(y+beta, delta).
   F_1 = e^{pi th_x s} G(s, beta)       - p_1 - K (p_p + p_m)/2 >= 0
   F_2 = e^{pi th_x s} G(s+delta, beta) - p_2 - K (p_p - p_m)/2 >= 0
   F_p = e^{pi th_y y} (G(y+beta,0) + G(y+beta,delta)) + p_p + K (p_1 + p_2) >= 0
   F_m = e^{pi th_y y} (G(y+beta,0) - G(y+beta,delta)) + p_m + K (p_1 - p_2) >= 0
with equality exactly on the node sets, for all (delta, beta) in every box of the certificate."""
import argparse
import json
import sys
from math import comb
sys.dont_write_bytecode = True
import certify_core as C
import verify_bilayer as VB
from certify_core_multi import Problem2
from certify_core import require, log, fl, PI, fact, up, Rejected
from flint import arb, fmpq, ctx

NW = 30
E = VB.E
S_A = fmpq(1, 100)
Y_M = fmpq(1, 2)


def Mm(y, delta, m, cache=True):
    """int_1^oo w^{-1/2-m} e^{-pi y w - pi delta/w} dw;  y > 0, delta >= 0 (exact rationals)"""
    key = ("y", int(y.p), int(y.q))
    z = PI * arb(y)
    x = PI * arb(delta)
    s = arb(0)
    p = arb(1)
    for i in range(NW + 1):
        s += p * E.get(key, z, m + i)
        p *= -x / (i + 1)
    return s + arb(0, (E.get(key, z, m + NW + 1) * x ** (NW + 1) / fact(NW + 1)).abs_upper())


def Eh(y, m):
    """E_{1/2+m}(pi y)"""
    return E.get(("y", int(y.p), int(y.q)), PI * arb(y), m)


class TargetY:
    has_param = True

    def __init__(self, dc, w, bc, v, thx, thy, J):
        self.dc, self.w, self.bc, self.v, self.J = dc, w, bc, v, J
        self.thx, self.thy = thx, thy
        require(dc - w > 0 and w > 0 and bc - v >= 0 and v > 0, "parameter box")
        require(PI * arb(max(dc + w, bc + v)) < 3, "parameters too large for the expansion of G")

    def theta(self, a):
        return self.thx if a in ("1", "2") else self.thy

    def singular(self, a):
        if a == "1":
            return arb(0)
        if a == "2":
            return arb(-(self.dc - self.w))
        return arb(-(self.bc - self.v))

    def G_coeff(self, a, c, k, o):
        j, l = o
        fk = fact(k) * fact(j) * fact(l)
        if a == "1":
            if j:
                return arb(0)
            return (-PI) ** (k + l) / fk * Mm(c, self.bc, l - k)
        if a == "2":
            return (-PI) ** (k + j + l) / fk * Mm(c + self.dc, self.bc, l - j - k)
        y = c + self.bc
        out = (-PI) ** (k + j + l) / fk * Mm(y, self.dc, j - k - l)
        if a == "m":
            out = -out
        if j == 0:
            out += (-PI) ** (k + l) / fk * Eh(y, -k - l)
        return out

    def taylor(self, a, c, order, o):
        th = PI * arb(self.theta(a))
        if a == "1" and o[0]:
            return [arb(0)] * (order + 1)
        G = [self.G_coeff(a, c, k, o) for k in range(order + 1)]
        ex = [(th * arb(c)).exp()]
        for k in range(order):
            ex.append(ex[-1] * th / (k + 1))
        return [sum((ex[i] * G[k - i] for i in range(k + 1)), arb(0)) for k in range(order + 1)]

    def _Eb(self, z, m):
        return E.get(("b", str(z.mid()), str(z.rad())), z, m)

    def _bound(self, a, ylo, i, j, l):
        """|d^i/ds^i of d^j_delta d^l_beta G_a| / (j! l!)  <=  this, for y-argument >= ylo (lower end)"""
        fac = PI ** (i + j + l) / (fact(j) * fact(l))
        z = PI * ylo
        if a == "1":
            return arb(0) if j else fac * self._Eb(z, l - i)
        if a == "2":
            return fac * self._Eb(z, l - j - i)
        out = self._Eb(z, j - i - l)
        if j == 0:
            out += self._Eb(z, -i - l)
        return fac * out

    def _leibniz(self, a, hi, m, dG):
        th = PI * arb(self.theta(a))
        return (th * hi).exp() * sum((comb(m, i) * th ** (m - i) * dG(i) for i in range(m + 1)), arb(0))

    def _lohi(self, c, rho):
        return (arb(c) - arb(rho)).lower(), (arb(c) + arb(rho)).upper()

    def deriv_sup(self, a, c, rho, m, orders, facs):
        lo, hi = self._lohi(c, rho)
        shift = {"1": fmpq(0), "2": self.dc, "p": self.bc, "m": self.bc}[a]
        ylo = (lo + arb(shift)).lower()
        require(ylo > 0, "target cell touches the singularity")

        def dG(i):
            return sum((f * self._bound(a, ylo, i, j, l) for (j, l), f in zip(orders, facs)), arb(0))

        return self._leibniz(a, hi, m, dG).upper()

    def param_rem(self, a, c, rho, m):
        lo, hi = self._lohi(c, rho)
        lo = lo.max(arb(0))
        shift = {"1": fmpq(0), "2": self.dc - self.w, "p": self.bc - self.v, "m": self.bc - self.v}[a]
        ylo = (lo + arb(shift)).lower()
        require(ylo > 0, "target cell touches the singularity (parameter remainder)")
        J1 = self.J + 1

        def dG(i):
            return sum((arb(self.w) ** j * arb(self.v) ** (J1 - j) * self._bound(a, ylo, i, j, J1 - j)
                        for j in range(J1 + 1)), arb(0))

        return self._leibniz(a, hi, m, dG).upper()

    def jet_tail(self, a, Ba, M):
        th = arb(self.theta(a))
        require(PI * M > 2 * self.J + 40, "M too small for the target tail")
        om_min = None
        ga_max = arb(0)
        for r in Ba.R:
            om, ga = Ba.cst[r]
            om_min = om.lower() if om_min is None else om_min.min(om.lower())
            ga_max = ga_max.max(up(ga))
        rate = PI * (1 - th)
        geo = (-rate * M).exp() / (1 - (-rate * arb(Ba.mingap)).exp())
        const = 2 * (PI * arb(self.w + self.v)).exp()
        return const * (1 + ga_max + PI * (1 + th)) / om_min * geo

    def sup_second_tail(self, a, s_lo):
        th = arb(self.theta(a))
        require(PI * s_lo > 2 * self.J + 40, "tail start too small for the target bound")
        return 2 * (PI * arb(self.w + self.v)).exp() * (PI * (1 + th)) ** 2 * (-PI * (1 - th) * s_lo).exp()


def energy(dc, bc):
    """energy per particle of one layer of the staggered square bilayer"""
    R = 9
    tot = arb(0)
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            tot += Mm(fmpq((2 * m + 1) ** 2 + (2 * n + 1) ** 2, 4) + dc, bc, 0)
            if m or n:
                k2 = fmpq(m * m + n * n)
                tot += Mm(k2, bc, 0) + Eh(k2 + bc, 0) + (-1) ** ((m + n) % 2) * Mm(k2 + bc, dc, 0)
    b = arb(bc).sqrt()
    const = Eh(bc, 1) + (PI.sqrt() * b).erf() / b + Mm(dc, bc, 1)
    return tot - const + arb(0, (-PI * (R - 1) ** 2).exp().abs_upper()), const


def mono_region(pr, a, tg, stats):
    """F_a > 0 on [0, Y_M] for a = p, m: the target is monotone in (y, beta, delta), the rest H is entire"""
    stack = [(Y_M * i / 16, Y_M * (i + 1) / 16) for i in range(16)][::-1]
    dmin, dmax = tg.dc - tg.w, tg.dc + tg.w
    bmax = tg.bc + tg.v
    th = PI * arb(tg.thy)
    low = None
    cells = 0
    while stack:
        lo, hi = stack.pop()
        c, rho = (lo + hi) / 2, (hi - lo) / 2
        y = hi + bmax
        if a == "p":
            g = Eh(y, 0) + Mm(y, dmax, 0)
        else:
            g = Eh(y, 0) - Mm(y, dmin, 0)
        hb, _ = pr.lower_value(a, c, rho, target=False)
        lb = ((th * arb(lo)).exp() * g + hb).lower()
        if lb > 0:
            cells += 1
            low = lb if low is None else low.min(lb)
            continue
        require(rho > fmpq(1, 2 ** 12), f"F_{a}: not certified near y = {fl(c):.5f} (bound {lb.str(5)})")
        stack += [(c, hi), (lo, c)]
    log(f"F_{a} > 0 on [0, {Y_M}]: {cells} cells, min >= {low.str(5)}")
    return low


def build_blocks(cert, nq=72):
    return VB.build_blocks(cert, argparse.Namespace(nq=nq))


def make_problem(cert, bx, blocks, thx, thy, M, K=16, sstar="100", nlow="70"):
    dmin, dmax = C.Q_(bx["dmin"]), C.Q_(bx["dmax"])
    bmin, bmax = C.Q_(bx["bmin"]), C.Q_(bx["bmax"])
    require(0 < dmin < dmax and 0 <= bmin < bmax, "box")
    dc, w = (dmin * dmin + dmax * dmax) / 2, (dmax * dmax - dmin * dmin) / 2
    bc, v = (bmin + bmax) / 2, (bmax - bmin) / 2
    J = int(cert["J"])
    orders = [(j, t - j) for t in range(J + 1) for j in range(t, -1, -1)]
    require([tuple(o) for o in cert["orders"]] == orders, "order list")
    tg = TargetY(dc, w, bc, v, thx, thy, J)
    pr = Problem2(blocks, VB.COUPLING, VB.SIGMA, tg, M, sstar, nlow, K, orders, [w, v])
    return pr, tg, (dmin, dmax, bmin, bmax, dc, bc)


def verify_box(cert, bx, blocks, thx, thy, M, cache):
    pr, tg, (dmin, dmax, bmin, bmax, dc, bc) = make_problem(cert, bx, blocks, thx, thy, M)
    kmin = 2 * PI * arb(bmin).sqrt()
    kmax = 2 * PI * arb(bmax).sqrt()
    log(f"==== d in [{dmin}, {dmax}], beta in [{bmin}, {bmax}]  i.e. kappa in [{kmin.str(8)}, {kmax.str(8)}]")
    pr.interpolation(bx["free"], bx["coeffs"], cache)
    Hp = pr.H_taylor("p", fmpq(0))[0][0]
    H1 = pr.H_taylor("1", fmpq(0))[0][0]
    en, const = energy(dc, bc)
    B = Hp + H1 - const
    log(f"bound at centre: {B.str(15)}    square bilayer: {en.str(15)}")
    require(B.overlaps(en) and B.rad() < 1e-3, "bound does not match the energy of the square bilayer")
    result = {}
    # F_1 near the origin: the target decreases in s and beta, H is entire
    hb, _ = pr.lower_value("1", S_A / 2, S_A / 2, target=False)
    om1 = (Mm(S_A, bmax, 0) + hb).lower()
    require(om1 > 0, f"F_1 near the origin: {om1.str(5)}")
    log(f"F_1 > 0 on (0, {S_A}]: >= {om1.str(5)}")
    for a, start in (("1", S_A), ("2", fmpq(0)), ("p", Y_M), ("m", Y_M)):
        om = None
        if a == "1":
            om = om1
        if a in ("p", "m"):
            om = mono_region(pr, a, tg, None)
        stats = dict(nodes=0, cells=0, minnode=None, mincell=None)
        pr.positivity(a, start, stats)
        log(f"F_{a}: {stats['nodes']} node cells (min F/(s-n)^2 >= {stats['minnode'][0].str(4)} at s={stats['minnode'][1]}), "
            f"{stats['cells']} other cells (min F >= {stats['mincell'][0].str(4)} at s={stats['mincell'][1]:.4f})")
        tm = pr.tail(a)
        c_a = stats["minnode"][0].min(stats["mincell"][0]).min(tm)
        if om is not None:
            c_a = c_a.min(om)
        log(f"F_{a}(s) >= {c_a.lower().str(5)} * min(1, dist(s, N_{a})^2)")
        result[a] = c_a.lower()
    log(f"box d in [{dmin}, {dmax}], beta in [{bmin}, {bmax}]: all sign conditions certified")
    return result


def main(argv=None):
    ctx.prec = 128
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--box", type=int, default=None)
    args = ap.parse_args(argv)
    cert = json.load(open(args.cert))
    try:
        require(cert["problem"] == "screened", "wrong certificate type")
        blocks, thx, thy, M = build_blocks(cert)
        cache = {}
        sel = range(len(cert["boxes"])) if args.box is None else [args.box]
        for k in sel:
            E.cache.clear()
            verify_box(cert, cert["boxes"][k], blocks, thx, thy, M, cache)
    except Rejected as e:
        print("VERIFICATION FAILED:", e)
        return 1
    for k in sel:
        bx = cert["boxes"][k]
        print(f"ALL CHECKS PASSED (box {k}): d in [{bx['dmin']}, {bx['dmax']}], beta in [{bx['bmin']}, {bx['bmax']}]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
