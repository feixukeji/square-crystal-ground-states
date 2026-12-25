#!/usr/bin/env python
"""Certification of the auxiliary functions for Theorem B (bilayer Wigner crystal).

usage: python verify_bilayer.py certificates/bilayer_d_0370_0485.json [--interval k]

For every plane distance d in each interval [dmin, dmax] of the certificate the program proves that
there are radial minorants f(x) <= 1/|x|, h(x) <= 1/sqrt(|x|^2+d^2) with f^ +- h^ >= 0, contacts exactly
on the node sets:   f = V at |x|^2 in N_1,  h = W at |x|^2 in N_2,
                    f^ + h^ = 0 at |k|^2 in N_p,  f^ - h^ = 0 at |k|^2 in N_m.
Ewald split:  V = V_L + V_S, W = W_L + W_S with V_L = int_0^pi (pi tau)^{-1/2} e^{-tau r^2} d tau.
Ansatz:  f - V_L = e^{-pi th_x s}(H_a+H_b)/2,  h - W_L = e^{-pi th_x s}(H_a-H_b)/2,
         s = |x|^2, delta = d^2,
  F_1 = e^{pi th_x s} (V - f)        = e^{pi th_x s} V_S(s)          - p_1 - K (p_p + p_m)/2 >= 0
  F_2 = e^{pi th_x s} (W - h)        = e^{pi th_x s} V_S(s+delta)    - p_2 - K (p_p - p_m)/2 >= 0
  F_p = e^{pi th_y y} (f^ + h^)(y)   = e^{pi th_y y} (V_L^ + W_L^)   + p_p + K (p_1 + p_2)   >= 0
  F_m = e^{pi th_y y} (f^ - h^)(y)   = e^{pi th_y y} (V_L^ - W_L^)   + p_m + K (p_1 - p_2)   >= 0
with E_p(z) = int_1^oo t^{-p} e^{-zt} dt,  V_S(s) = E_{1/2}(pi s),  V_L^(y) = E_{1/2}(pi y),
     W_L^(y) = int_1^oo w^{-1/2} e^{-pi y w - pi delta/w} dw.
"""
import argparse
import json
import sys
from math import comb
from flint import arb, fmpq, ctx
from certify_core import (Block, Problem, Rejected, require, log, Q_, fl, PI, fact, up)

HALF = fmpq(1, 2)
NW = 30            # terms of the expansion of W_L^ in delta


class Expint:
    """E_p(z) for half-integers p, cached per z"""

    def __init__(self):
        self.cache = {}

    def table(self, key, z):
        t = self.cache.get(key)
        if t is None:
            t = self.cache[key] = {"z": z, 0: (PI / z).sqrt() * z.sqrt().erfc()}    # E_{1/2}
        return t

    def get(self, key, z, m):
        """E_{1/2 + m}(z)"""
        t = self.table(key, z)
        if m in t:
            return t[m]
        if m < 0:
            # downward recurrence E_p = (e^-z - p E_{p+1}) / z, all terms positive for p < 0
            low = min(k for k in t if k != "z")
            e = (-t["z"]).exp()
            for k in range(low - 1, m - 1, -1):
                p = arb(fmpq(2 * k + 1, 2))
                t[k] = (e - p * t[k + 1]) / t["z"]
            return t[m]
        t[m] = t["z"].expint(arb(fmpq(2 * m + 1, 2)))
        return t[m]


E = Expint()


class TargetB:
    has_param = True

    def __init__(self, dc, w, thx, thy, J):
        self.dc, self.w, self.J = dc, w, J        # delta = dc + delta', |delta'| <= w  (fmpq)
        self.thx, self.thy = thx, thy
        require(dc - w > 0 and w > 0, "delta interval")
        require(PI * arb(dc + w) < 1, "delta too large for the expansion of W_L^")

    def theta(self, a):
        return self.thx if a in ("1", "2") else self.thy

    def singular(self, a):
        return arb(-(self.dc - self.w)) if a == "2" else arb(0)

    # ---- the factor G of g = +- e^{pi theta s} G :  Taylor coefficient (s-c)^k (delta-dc)^j
    def G_coeff(self, a, c, k, j):
        if a == "1":
            if j:
                return arb(0)
            z = PI * arb(c)
            return (-PI) ** k / fact(k) * E.get(("x", int(c.p), int(c.q)), z, -k)
        if a == "2":
            u = c + self.dc
            return (-PI) ** (k + j) / (fact(k) * fact(j)) * E.get(("x", int(u.p), int(u.q)), PI * arb(u), -k - j)
        key = ("x", int(c.p), int(c.q))
        z = PI * arb(c)
        x = PI * arb(self.dc)
        s = arb(0)
        p = arb(1)
        for i in range(NW + 1):
            s += p * E.get(key, z, j - k + i)
            p *= -x / (i + 1)
        s += arb(0, (2 * E.get(key, z, j - k + NW) * x ** (NW + 1) / fact(NW + 1)).abs_upper())
        v = (-PI) ** (k + j) / (fact(k) * fact(j)) * s
        if j == 0:
            V = (-PI) ** k / fact(k) * E.get(key, z, -k)
            return V + v if a == "p" else V - v
        return v if a == "p" else -v

    def taylor(self, a, c, order, j):
        th = PI * arb(self.theta(a))
        if a == "1" and j:
            return [arb(0)] * (order + 1)
        G = [self.G_coeff(a, c, k, j) for k in range(order + 1)]
        ex = [(th * arb(c)).exp()]
        for k in range(order):
            ex.append(ex[-1] * th / (k + 1))
        return [sum((ex[i] * G[k - i] for i in range(k + 1)), arb(0)) for k in range(order + 1)]

    # ---- bounds for derivatives
    def _lohi(self, c, rho):
        lo = (arb(c) - arb(rho)).lower()
        hi = (arb(c) + arb(rho)).upper()
        return lo, hi

    def _E(self, z, m):
        return E.get(("b", str(z.mid()), str(z.rad())), z, m)

    def _leibniz(self, a, hi, m, dG):
        """sup |d^m (e^{pi theta s} G)| from bounds dG(i) >= |G^(i)|"""
        th = PI * arb(self.theta(a))
        return (th * hi).exp() * sum((comb(m, i) * th ** (m - i) * dG(i) for i in range(m + 1)), arb(0))

    def deriv_sup(self, a, c, rho, m):
        """sum_j w^j sup over the cell of |d^m/ds^m g_j|"""
        lo, hi = self._lohi(c, rho)
        w = arb(self.w)
        if a == "2":
            z = PI * (lo + arb(self.dc))
        else:
            z = PI * lo
        require(z > 0, "target cell touches the singularity")

        def dG(i):
            if a == "1":
                return PI ** i * self._E(z, -i)
            if a == "2":
                return sum(((PI * w) ** j / fact(j) * PI ** i * self._E(z, -i - j) for j in range(self.J + 1)), arb(0))
            return PI ** i * self._E(z, -i) + sum(((PI * w) ** j / fact(j) * PI ** i * self._E(z, j - i)
                                                  for j in range(self.J + 1)), arb(0))

        return self._leibniz(a, hi, m, dG).upper()

    def param_rem(self, a, c, rho, m):
        """sup over the cell and |delta-dc| <= w of |d^m/ds^m (g - sum_{j<=J} g_j (delta-dc)^j)|"""
        if a == "1":
            return arb(0)
        lo, hi = self._lohi(c, rho)
        lo = lo.max(arb(0)) if a == "2" else lo
        J1 = self.J + 1
        fac = (PI * arb(self.w)) ** J1 / fact(J1)
        if a == "2":
            z = PI * (lo + arb(self.dc - self.w))
            dG = lambda i: fac * PI ** i * self._E(z, -i - J1)
        else:
            z = PI * lo
            dG = lambda i: fac * PI ** i * self._E(z, J1 - i)
        require(z > 0, "target cell touches the singularity")
        return self._leibniz(a, hi, m, dG).upper()

    # ---- far away:  |G^(i)(s)| <= pi^{i+j}/j! e^{-pi s}  (E_{-p}(z) <= e^{-z}/(z-p) <= e^{-z} for z >= p+1)
    def jet_tail(self, a, Ba, M):
        th = arb(self.theta(a))
        require(PI * M > self.J + 40, "M too small for the target tail")
        om_min = None
        ga_max = arb(0)
        for r in Ba.R:
            om, ga = Ba.cst[r]
            om_min = om.lower() if om_min is None else om_min.min(om.lower())
            ga_max = ga_max.max(up(ga))
        rate = PI * (1 - th)
        geo = (-rate * M).exp() / (1 - (-rate * arb(Ba.mingap)).exp())
        const = 2 * (PI * arb(self.w)).exp()
        return const * (1 + ga_max + PI * (1 + th)) / om_min * geo

    def sup_second_tail(self, a, s_lo):
        th = arb(self.theta(a))
        require(PI * s_lo > self.J + 40, "tail start too small for the target bound")
        return 2 * (PI * arb(self.w)).exp() * (PI * (1 + th)) ** 2 * (-PI * (1 - th) * s_lo).exp()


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


def check_covering(blocks, limit=5000):
    """the node sets contain every squared length which the staggered square lattices occupy"""
    for n in sorted(sums_of_two_squares(limit)):
        if n == 0:
            continue
        require(blocks["1"].residue(fmpq(n)) is not None, f"norm {n} missing from node set 1")
        b = "p" if n % 2 == 0 else "m"
        require(blocks[b].residue(fmpq(n)) is not None, f"norm {n} missing from node set {b}")
    for i in range(0, 70):
        for j in range(0, 70):
            n = fmpq((2 * i + 1) ** 2 + (2 * j + 1) ** 2, 4)
            require(blocks["2"].residue(n) is not None, f"half-shifted norm {n} missing from node set 2")


def Esq(d):
    """energy per particle of one layer of the staggered square bilayer (Ewald), = U/n"""
    d = arb(d)
    R = 9
    tot = arb(0)
    delta = d * d
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            rho2 = arb(fmpq((2 * m + 1) ** 2 + (2 * n + 1) ** 2, 4)) + delta
            tot += (PI * rho2).sqrt().erfc() / rho2.sqrt()
            if m or n:
                r = arb(m * m + n * n).sqrt()
                V = (PI.sqrt() * r).erfc() / r
                k = r
                W = ((-2 * PI * k * d).exp() * (PI.sqrt() * (k - d)).erfc()
                     + (2 * PI * k * d).exp() * (PI.sqrt() * (k + d)).erfc()) / (2 * k)
                tot += V + V + (-1) ** ((m + n) % 2) * W
    s0 = 2 * (-PI * delta).exp() - 2 * PI * d * (PI.sqrt() * d).erfc()
    return tot - 4 - s0 + arb(0, (-PI * (R - 1) ** 2).exp().abs_upper()), s0


def build_blocks(cert, args):
    thx, thy = Q_(cert["theta_x"]), Q_(cert["theta_y"])
    M = int(cert["M"])
    require(M >= 120, "M too small")
    blocks = {}
    for name in ("1", "2", "p", "m"):
        d = cert["blocks"][name]
        th, th2 = (thx, thy) if name in ("1", "2") else (thy, thx)
        width = Q_(cert.get("quadrature_piece_width", "1/8"))
        blocks[name] = Bb = Block(name, d["P"], d["R"], d["free_nodes"], th, th2, M, args.nq, width)
        log(f"block {name}: P={Bb.P} |R|={Bb.k} tau={Bb.tau} nodes={len(Bb.nodes)} points={Bb.NT} Nq={Bb.Nq} "
            f"lambda_max={Bb.lmax.str(4)} z_max={Bb.zmax.str(4)} q_min={Bb.qmin.str(4)} kappa={Bb.kappa.str(4)}")
    check_covering(blocks)
    return blocks, thx, thy, M


COUPLING = {"1": {"p": -HALF, "m": -HALF}, "2": {"p": -HALF, "m": HALF},
            "p": {"1": fmpq(1), "2": fmpq(1)}, "m": {"1": fmpq(1), "2": fmpq(-1)}}
SIGMA = {"1": -1, "2": -1, "p": 1, "m": 1}
S_A = fmpq(1, 100)          # near-origin segment for F_1
Y_A = fmpq(1, 50)           # near-origin segment for F_p, F_m


def near_origin(pr, a, sa):
    """F_a > 0 on (0, sa] for the blocks with a singular target: F = g + H, g >= g_min, H entire"""
    K, J = pr.K, pr.J
    H = pr.H_taylor(a, fmpq(0))
    r = arb(sa)
    w = pr.w
    bound = -H[0][0]
    p = arb(1)
    for k in range(1, K + 1):
        p *= r
        bound += up(H[0][k]) * p
    for j in range(1, J + 1):
        p = arb(1)
        t = arb(0)
        for k in range(K + 1):
            t += up(H[j][k]) * p
            p *= r
        bound += w ** j * t
    bound += pr.deriv_sup(a, K + 1, arb(0)) * r ** (K + 1) / fact(K + 1)
    tg = pr.g
    z = PI * r
    V = (PI / z).sqrt() * z.sqrt().erfc()             # E_{1/2}(pi sa), decreasing in s
    if a in ("1", "p"):
        gmin = V                                      # e^{..} >= 1, W_L^ >= 0
    else:
        # V_L^ - W_L^ is >= 0, decreasing in y and increasing in delta
        x = PI * arb(tg.dc - tg.w)
        s = arb(0)
        q = arb(1)
        for i in range(NW + 1):
            s += q * E.get(("o", int(sa.p), int(sa.q)), z, i)
            q *= -x / (i + 1)
        s += arb(0, (2 * E.get(("o", int(sa.p), int(sa.q)), z, NW) * x ** (NW + 1) / fact(NW + 1)).abs_upper())
        gmin = V - s
    margin = gmin - bound
    require(margin > 0, f"F_{a} near the origin: target >= {gmin.str(5)}, -H <= {bound.str(5)}")
    log(f"F_{a} > 0 on (0, {sa}]: target >= {gmin.lower().str(5)}, -H <= {bound.upper().str(5)}")
    return margin.lower()


def verify_interval(cert, iv, blocks, thx, thy, M, cache, args):
    dmin, dmax = Q_(iv["dmin"]), Q_(iv["dmax"])
    require(0 < dmin < dmax, "interval")
    dc = (dmin * dmin + dmax * dmax) / 2
    w = (dmax * dmax - dmin * dmin) / 2
    J = int(iv["J"])
    log(f"==== d in [{dmin}, {dmax}]   delta = d^2 = {dc} +- {w}   J = {J}")
    require(len(iv["free"]) == J + 1 and len(iv["coeffs"]) == J + 1, "parameter orders")
    target = TargetB(dc, w, thx, thy, J)
    pr = Problem(blocks, COUPLING, SIGMA, target, M, args.sstar, args.nlow, K=args.K, J=J, width=w)
    pr.interpolation(iv["free"], iv["coeffs"], cache)
    # consistency with complementary slackness at the centre of the interval:
    # -(f(0) + q^(0) + s^(0)) = F_p-part(0) + F_1-part(0) - 4 - s0  equals the energy of the square bilayer
    Hp = pr.H_taylor("p", fmpq(0))[0][0]
    H1 = pr.H_taylor("1", fmpq(0))[0][0]
    energy, s0 = Esq(arb(dc).sqrt())
    B = Hp + H1 - 4 - s0
    log(f"bound at delta={fl(dc):.6f}: {B.str(15)}    square bilayer: {energy.str(15)}")
    require(B.overlaps(energy) and B.rad() < 1e-4, "bound does not match the energy of the square bilayer")
    result = {}
    for a, start, origin in (("1", S_A, True), ("2", fmpq(0), False), ("p", Y_A, True), ("m", Y_A, True)):
        om = near_origin(pr, a, start) if origin else None
        stats = dict(nodes=0, cells=0, minnode=None, mincell=None)
        pr.positivity(a, start, stats)
        log(f"F_{a}: {stats['nodes']} node cells (min F'' >= {stats['minnode'][0].str(4)} at s={stats['minnode'][1]}), "
            f"{stats['cells']} other cells (min F >= {stats['mincell'][0].str(4)} at s={stats['mincell'][1]:.4f})")
        tm = pr.tail(a)
        c_a = (stats["minnode"][0] / 2).min(stats["mincell"][0]).min(tm)
        if om is not None:
            c_a = c_a.min(om)
        log(f"F_{a}(s) >= {c_a.lower().str(5)} * min(1, dist(s, N_{a})^2)")
        result[a] = c_a.lower()
    log(f"d in [{dmin}, {dmax}]: all sign conditions certified")
    return result


def main(argv=None):
    ctx.prec = 128
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--K", type=int, default=16)
    ap.add_argument("--nq", type=int, default=72)
    ap.add_argument("--sstar", default="100")
    ap.add_argument("--nlow", default="70")
    ap.add_argument("--interval", type=int, default=None, help="verify a single interval of the certificate")
    args = ap.parse_args(argv)
    cert = json.load(open(args.cert))
    try:
        require(cert["problem"] == "bilayer", "wrong certificate type")
        blocks, thx, thy, M = build_blocks(cert, args)
        cache = {}
        ivs = cert["intervals"]
        sel = range(len(ivs)) if args.interval is None else [args.interval]
        for k in sel:
            E.cache.clear()
            verify_interval(cert, ivs[k], blocks, thx, thy, M, cache, args)
        for k in range(1, len(ivs)):
            require(Q_(ivs[k]["dmin"]) == Q_(ivs[k - 1]["dmax"]), "intervals do not abut")
    except Rejected as e:
        print("VERIFICATION FAILED:", e)
        return 1
    what = "all intervals" if args.interval is None else f"interval {args.interval}"
    lo, hi = ivs[sel[0]]["dmin"], ivs[sel[-1]]["dmax"]
    print(f"ALL CHECKS PASSED ({what}): the certificate inequalities hold for every d in [{lo}, {hi}]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
