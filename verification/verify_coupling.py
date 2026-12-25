#!/usr/bin/env python
"""Certification for unequal intra-species couplings.

usage: python verify_coupling.py certificates/coupling_alpha_0500_0800.json 1
       python verify_coupling.py certificates/coupling_alpha_0497_0845.json 3/10

Difference function: r(s) = Pi_D(s) [C + sum_{n in {0} u N_D} e_n/(s-n)],
Pi_D = prod_{r in {0,1,2,4,5}} 2 sin(pi (s-r)/8),  N_D = {n >= 1: n mod 8 in {0,1,2,4,5}} = N_e u N_o.
Fourier: e^{-pi th |x|^2} r  ->  e^{-pi th |xi|^2} K r.   H_D(s) = e^{-pi (1-th) s} - r(s) + K r(s).
Proved here:
  (i)  there is an exact summable solution (e_n) near the reference with H_D = 0 on N_D;
  (ii) for every coupling alpha of the LLL certificate named in the input,
       F_e F_o >= kappa^2 H_D^2 on [0, infinity), strictly off N_D,
       where kappa is the second argument."""
import json
import os
import sys
sys.dont_write_bytecode = True
import certify_core as C
from certify_core import require, log, fl, PI, fact, up, Rejected, I
from problems import CERT, problem_lll
from flint import arb, acb, arb_mat, fmpq, ctx

P = 8
RES = [0, 1, 2, 4, 5]
KD = len(RES)
TL = [fmpq(2 * l - KD, P) for l in range(KD + 1)]
CUTS = sorted([float(t) for t in [0]] + [int(t.p) / int(t.q) for t in TL])


class DBlock:
    def __init__(self, theta, M, Nq=60):
        self.th, self.M = arb(theta), M
        require(theta > 0, "theta")
        self.nodes = [n for n in range(1, M + 1) if n % P in RES]
        self.res = [r for r in RES]
        # Fourier coefficients of Pi_D
        poly = [acb(1)]
        for r in RES:
            e = (I * PI * arb(fmpq(r, P))).exp()
            fac = [I * e, -I * e.conjugate()]          # 2 sin(pi (s-r)/8) = -i e^{i pi (s-r)/8} + i e^{-...}
            new = [acb(0)] * (len(poly) + 1)
            for i1, x in enumerate(poly):
                for i2, y in enumerate(fac):
                    new[i1 + i2] += x * y
            poly = new
        self.pl = poly                                  # poly[l] ~ t_l = (2l-5)/8
        for s in (arb("0.3137"), arb("7.771")):
            v = sum((self.pl[l] * (I * PI * arb(TL[l]) * s).exp() for l in range(KD + 1)), acb(0))
            require(up(v.real - self.Pi(s)) < arb("1e-30") and up(v.imag) < arb("1e-30"), "sine product")
        self.abs_pl = [abs(p) for p in self.pl]
        cuts = [fmpq(-5, 8), fmpq(-3, 8), fmpq(-1, 8), fmpq(0), fmpq(1, 8), fmpq(3, 8), fmpq(5, 8)]
        gl = [arb.legendre_p_root(Nq, i, weight=True) for i in range(Nq)]
        self.Nq = Nq
        self.pieces = []
        for a, b in zip(cuts[:-1], cuts[1:]):
            m = 1
            while (b - a) / m > fmpq(1, 8):
                m += 1
            for i in range(m):
                lo = a + (b - a) * i / m
                h = (b - a) / (2 * m)
                mid = lo + h
                pos = mid > 0
                act = [l for l in range(KD + 1) if (TL[l] > 0 and TL[l] >= mid + h) if pos] if pos else \
                      [l for l in range(KD + 1) if (TL[l] < 0 and TL[l] <= mid - h)]
                self.pieces.append((mid, h, act, 1 if pos else -1))
        self.T, self.W = [], []
        for mid, h, act, sg in self.pieces:
            for x, w in gl:
                self.T.append(arb(mid) + arb(h) * x)
                self.W.append(arb(h) * w)
        self.atoms_t = [arb(t) for t in TL]
        th = self.th
        self.allT = self.T + self.atoms_t
        self.lam = [1 / (th - I * t) for t in self.allT]
        self.z = [-1 / (t + I * th) - I * th for t in self.allT]
        # real-line bounds per piece (entries: pieces, then atoms)
        self.ent = []          # (lambda_max, z_max, q_min, t_max)
        for mid, h, act, sg in self.pieces:
            lo, hi = abs(mid - h), abs(mid + h)
            tmin, tmax = (lo, hi) if lo < hi else (hi, lo)
            lam = (1 / (th * th + arb(tmin) ** 2).sqrt()).upper()
            z = (1 / (th * th + arb(tmin) ** 2).sqrt() + th).upper()
            q = (PI * (th / (th * th + arb(tmax) ** 2) - th)).lower()
            self.ent.append((lam, z, q, arb(tmax).upper()))
        for t in TL:
            a = abs(arb(t))
            z = -1 / (acb(arb(t)) + I * th) - I * th
            self.ent.append(((1 / (th * th + a * a).sqrt()).upper(), up(z), (PI * z.imag).lower(), a.upper()))
        for e in self.ent:
            require(e[2] > 0, "kernel does not decay")
        # unit total variation of a coefficient e_n, and of C, per entry
        self.ue = [(2 * arb(h) * PI * sum((self.abs_pl[l] for l in act), arb(0))).upper()
                   for mid, h, act, sg in self.pieces] + [arb(0)] * (KD + 1)
        self.uc = [arb(0)] * len(self.pieces) + [self.abs_pl[l].upper() for l in range(KD + 1)]
        # disc data for the quadrature error
        self.disc = []
        for mid, h, act, sg in self.pieces:
            R = 2 * h
            require(arb(R) < th, "quadrature disc reaches the pole")
            umin, umax = th - arb(R), th + arb(R)
            A = abs(arb(mid)) + arb(R)
            fmin = (umin / (A * A + umin * umin)).min(umax / (A * A + umax * umax))
            neg = (th - fmin).upper().max(arb(0))
            sp = PI * sum((self.abs_pl[l] for l in act), arb(0))
            self.disc.append(((1 / umin).upper(), (1 / umin + th).upper(), neg, sp.upper(), R))
        self.omega = {}
        for r in RES:
            m = r if r > 0 else P
            v = sum((self.pl[l] * I * PI * arb(TL[l]) * (I * PI * arb(TL[l] * m)).exp() for l in range(KD + 1)), acb(0))
            self.omega[m % (2 * P)] = v.real
            v2 = sum((self.pl[l] * I * PI * arb(TL[l]) * (I * PI * arb(TL[l] * (m + P))).exp() for l in range(KD + 1)),
                     acb(0))
            self.omega[(m + P) % (2 * P)] = v2.real

    def Pi(self, s):
        out = arb(1)
        for r in RES:
            out *= 2 * (PI * (s - r) / P).sin()
        return out

    def om(self, n):
        v = self.omega[n % (2 * P)]
        require(abs(v) > 0, "omega")
        return v

    def masses(self, cols, C):
        """masses at quadrature points and atoms of the list  e_n (dict n -> arb), constant C"""
        out = [acb(0)] * len(self.allT)
        q = 0
        for mid, h, act, sg in self.pieces:
            inner = {n: sum((self.pl[l] * (I * PI * arb(TL[l] * n)).exp() for l in act), acb(0)) for n in cols}
            for _ in range(self.Nq):
                t, w = self.T[q], self.W[q]
                v = sum((cols[n] * inner[n] * (-I * PI * t * n).exp() for n in cols), acb(0))
                out[q] = v * I * PI * sg * w
                q += 1
        for l in range(KD + 1):
            out[q + l] = self.pl[l] * C
        return out

    def quad_err(self, l1w, s_abs):
        """per piece: bound of the quadrature error of int f(t) density(t) dt, density of a list with
        sum |e_n| e^{pi n R} = l1w[R]"""
        out = []
        for (mid, h, act, sg), (lm, zm, neg, sp, R) in zip(self.pieces, self.disc):
            out.append(8 * arb(h) * arb(4) ** (-self.Nq) * sp * l1w[(int(R.p), int(R.q))])
        return out


def build_D(cert, M):
    th = C.Q_(cert["theta"])
    D = DBlock(th, M)
    return D


def solve_D(D, dep):
    """proves existence of the exact solution; returns coefficient data"""
    M = D.M
    e0, Cc = arb(C.Q_(dep["e0"])), arb(C.Q_(dep["C"]))
    nodes = D.nodes
    require(len(dep["coeffs"]) == len(nodes), "reference list length")
    xref = [arb(float.fromhex(v)) for v in dep["coeffs"]]
    n = len(nodes)
    weights = {}
    for (mid, h, act, sg), (lm, zm, neg, sp, R) in zip(D.pieces, D.disc):
        weights[(int(R.p), int(R.q))] = R

    def l1w_of(cols):
        return {k: sum((up(v) * (PI * m * arb(R)).exp() for m, v in cols.items()), arb(0)) for k, R in weights.items()}

    # K phi_m at the nodes, with quadrature error
    cols_all = [0] + nodes
    Kphi = {}
    zq = D.z
    E = [[D.lam[q] * (I * PI * zq[q] * m).exp() for q in range(len(D.allT))] for m in nodes]
    mass_cols = []
    for k in cols_all:
        mass_cols.append(D.masses({k: arb(1)}, arb(0)))
    mass_cols.append(D.masses({}, arb(1)))
    Wm = acb_mat_cols(mass_cols)
    V = acb_mat_cols_rows(E) * Wm
    errs = []
    for j, k in enumerate(cols_all):
        qe = D.quad_err(l1w_of({k: arb(1)}), None)
        errs.append(qe)
    Kv = [[None] * (len(cols_all) + 1) for _ in nodes]
    for i, m in enumerate(nodes):
        fac = [lm * (PI * m * neg).exp() for (lm, zm, neg, sp, R) in D.disc]
        for j in range(len(cols_all) + 1):
            err = sum((errs[j][p] * fac[p] for p in range(len(fac))), arb(0)) if j < len(cols_all) else arb(0)
            Kv[i][j] = V[i, j].real + arb(0, err.upper())
    log("D system assembled")
    # finite block: (I - M) x = b
    L = [[(arb(1) if i == j else arb(0)) - Kv[i][j + 1] / D.om(nodes[i]) for j in range(n)] for i in range(n)]
    Lm = arb_mat(L)
    Linv = Lm.inv()
    N = arb(0)
    for c in range(n):
        N = N.max(sum((abs(Linv[r, c]) for r in range(n)), arb(0)).upper())
    N = N.upper()
    require(N.is_finite() and N < 1000, "D finite block not invertible")
    th = D.th
    g = lambda m: (-PI * (1 - th) * m).exp()

    def colsum(mass_bound, m0):
        """sum over nodes m > m0 of |K p (m)|/|omega_m| for a measure with entry masses mass_bound"""
        tot = arb(0)
        for r in RES:
            first = r if r > 0 else P
            while first <= m0:
                first += P
            om = abs(D.om(first)).lower().min(abs(D.om(first + P)).lower())
            for mm, e in zip(mass_bound, D.ent):
                tot += mm * e[0] / om * (-e[2] * first).exp() / (1 - (-e[2] * P).exp())
        return tot.upper()

    S = colsum(D.ue, 0)
    delta = colsum(D.ue, M)
    # residual
    res = []
    for i, m in enumerate(nodes):
        v = g(m) / D.om(m) + (Kv[i][0] * e0 + Kv[i][-1] * Cc) / D.om(m)
        v -= sum((L[i][j] * xref[j] for j in range(n)), arb(0))
        res.append(v)
    rF = sum((abs(v) for v in res), arb(0)).upper()
    l1 = sum((up(x) for x in xref), up(e0))
    mass_b = [(l1 * a + up(Cc) * b).upper() for a, b in zip(D.ue, D.uc)]
    om_min = min((abs(D.om(m)).lower() for m in range(1, 40) if m % P in RES), key=lambda x: float(x.mid()))
    rT = colsum(mass_b, M) + (g(M) / (1 - g(1)) / om_min).upper()
    denom = 1 - delta - delta * N * S
    require(denom > arb("0.5"), "Schur complement not small")
    uT = ((rT + delta * N * rF) / denom).upper()
    uF = (N * (rF + S * uT)).upper()
    Delta = (uF + uT).upper()
    log(f"D: N* <= {N.str(5)}, S <= {S.str(5)}, delta <= {delta.str(5)}, l1 distance to exact solution <= {Delta.str(5)}")
    require(Delta < arb("1e-6"), "D correction too large")
    cols = {0: e0}
    for m, x in zip(nodes, xref):
        cols[m] = x
    return dict(cols=cols, C=Cc, Delta=Delta, mass=D.masses(cols, Cc), l1w=l1w_of(cols))


def acb_mat_cols(cols):
    from flint import acb_mat
    return acb_mat([[c[q] for c in cols] for q in range(len(cols[0]))])


def acb_mat_cols_rows(rows):
    from flint import acb_mat
    return acb_mat(rows)


class HD:
    """H_D and its derivative on cells"""

    def __init__(self, D, sol, K=16):
        from flint import acb_mat
        self.D, self.sol, self.K = D, sol, K
        rows, rowsK = [], []
        cur = [acb(1)] * len(D.allT)
        curK = list(D.lam)
        for k in range(K + 1):
            rows.append(cur)
            rowsK.append(curK)
            cur = [cur[q] * I * PI * D.allT[q] / (k + 1) for q in range(len(D.allT))]
            curK = [curK[q] * I * PI * D.z[q] / (k + 1) for q in range(len(D.allT))]
        self.AM, self.BM = acb_mat(rows), acb_mat(rowsK)
        # variation per entry of the exact list
        l1 = sum((up(v) for v in sol["cols"].values()), arb(0)) + sol["Delta"]
        self.var = [(l1 * a + up(sol["C"]) * b).upper() for a, b in zip(D.ue, D.uc)]
        self.cache = {}

    def dbound(self, m, lo):
        """sup over s >= lo of |d^m H_D|"""
        D = self.D
        th = D.th
        tot = (PI * (1 - th)) ** m * (-PI * (1 - th) * lo).exp()
        for mm, e in zip(self.var, D.ent):
            tot += mm * (PI * e[3]) ** m + mm * e[0] * (PI * e[1]) ** m * (-e[2] * lo).exp()
        return tot.upper()

    def taylor(self, c):
        """Taylor coefficients of H_D at c (reference list, widened by quadrature error and Delta)"""
        key = (int(c.p), int(c.q))
        if key in self.cache:
            return self.cache[key]
        from flint import acb_mat
        D, K = self.D, self.K
        ca = arb(c)
        va = acb_mat([[self.sol["mass"][q] * (I * PI * D.allT[q] * ca).exp()] for q in range(len(D.allT))])
        vb = acb_mat([[self.sol["mass"][q] * (I * PI * D.z[q] * ca).exp()] for q in range(len(D.allT))])
        A, B = self.AM * va, self.BM * vb
        qe = D.quad_err(self.sol["l1w"], None)
        r = PI * (1 - D.th)
        gt = (-r * ca).exp()
        out = []
        unit = D.ue
        for k in range(K + 1):
            err = arb(0)
            for p, ((mid, h, act, sg), (lm, zm, neg, sp, R)) in enumerate(zip(D.pieces, D.disc)):
                A_ = abs(arb(mid)) + arb(R)
                err += qe[p] * ((PI * ca * arb(R)).exp() * (PI * A_) ** k + lm * (PI * ca * neg).exp() * (PI * zm) ** k)
            for mm, e in zip(unit, D.ent):
                err += self.sol["Delta"] * mm * ((PI * e[3]) ** k + e[0] * (PI * e[1]) ** k * (-e[2] * ca).exp())
            v = gt - A[k, 0].real + B[k, 0].real + arb(0, (err / fact(k)).abs_upper())
            out.append(v)
            gt = gt * (-r) / (k + 1)
        self.cache[key] = out
        return out

    def sup(self, c, rho, deriv=False):
        f = self.taylor(c)
        K = self.K
        r = arb(rho)
        lo = (arb(c) - r).lower()
        lo = lo.max(arb(0))
        s = arb(0)
        p = arb(1)
        for k in range(1 if deriv else 0, K + 1):
            s += (k if deriv else 1) * up(f[k]) * p
            p *= r
        n = K + 1
        m = n - 1 if deriv else n
        s += self.dbound(n, lo) * r ** m / fact(m)
        return s.upper()


def check(pr, hd, kappa, Sstar=fmpq(60)):
    """F_e F_o >= kappa^2 H_D^2 on [0, Sstar], strictly off the nodes"""
    nodes = [n for n in range(1, int(float(fl(Sstar))) + 2) if n % P in RES and n - fmpq(1, 4) < Sstar]
    k2 = arb(C.Q_(kappa)) ** 2
    worst = None
    cells = 0
    prev = fmpq(0)

    def regular(lo, hi):
        nonlocal worst, cells
        n = 1
        while (hi - lo) / n > fmpq(1, 4):
            n += 1
        stack = [(lo + (hi - lo) * i / n, lo + (hi - lo) * (i + 1) / n) for i in range(n)][::-1]
        while stack:
            x, y = stack.pop()
            c, rho = (x + y) / 2, (y - x) / 2
            fe, _ = pr.lower_value("e", c, rho)
            fo, _ = pr.lower_value("o", c, rho)
            if fe > 0 and fo > 0:
                h = hd.sup(c, rho)
                q = (fe * fo - k2 * h * h).lower()
                if q > 0:
                    cells += 1
                    ratio = ((fe * fo).sqrt() / h).lower()
                    worst = ratio if worst is None else worst.min(ratio)
                    continue
            require(rho > fmpq(1, 2 ** 11), f"cell not certified near s = {fl(c):.5f}")
            stack.extend([(c, y), (x, c)])

    for n in nodes:
        a, b = ("e", "o") if n % 2 == 0 else ("o", "e")
        require(pr.blocks[a].residue(fmpq(n)) is not None, f"{n} is not a node of F_{a}")
        rho = fmpq(1, 4)
        while True:
            second = pr.lower_second(a, fmpq(n), rho)
            other, _ = pr.lower_value(b, fmpq(n), rho)
            if second > 0 and other > 0:
                dh = hd.sup(fmpq(n), rho, deriv=True)
                if (second / 2 * other - k2 * dh * dh).lower() > 0:
                    ratio = ((second / 2 * other).sqrt() / dh).lower()
                    worst = ratio if worst is None else worst.min(ratio)
                    break
            require(rho > fmpq(1, 128), f"node {n} not certified")
            rho = rho / 2
        if n - rho > prev:
            regular(prev, n - rho)
        prev = n + rho
    if prev < Sstar:
        regular(prev, Sstar)
    log(f"[0, {Sstar}]: {len(nodes)} node cells, {cells} other cells, sqrt(F_e F_o) >= {worst.str(5)} |H_D|")


def check_tail(pr, hd, D, sol, kappa, Sstar=fmpq(60)):
    """s >= Sstar: F_a >= Pi_a margin_a/kappa_a,  |H_D| <= |Pi_D| (sup|R| + sup|Z'|/kappa_D),  Pi_D^2 = Pi_e Pi_o"""
    for s in (arb("0.417"), arb("13.03")):
        require(up(D.Pi(s) ** 2 - pr.blocks["e"].Pi(s) * pr.blocks["o"].Pi(s)) < arb("1e-30"), "Pi_D^2")
    Ee = pr.tail("e") / pr.blocks["e"].kappa
    Eo = pr.tail("o") / pr.blocks["o"].kappa
    # barrier for Pi_D: |Pi_D(s)| >= kD dist(s, N_D)  (log-concavity on half gaps)
    kD = None
    for i, a in enumerate(RES):
        b = RES[(i + 1) % len(RES)] + (P if i + 1 == len(RES) else 0)
        gap = b - a
        mid = abs(D.Pi(arb(a) + arb(fmpq(gap, 2)))) / (arb(gap) / 2)
        for v in (mid, abs(D.om(a if a else P)), abs(D.om(b))):
            kD = v if kD is None else kD.min(v)
    kD = kD.lower()
    require(kD > 0, "barrier")
    low = [n for n in sol["cols"] if n <= 40]
    # sup |R| on s >= Sstar, R = C + sum_{n<=40} e_n/(s-n)
    supR = up(sol["C"]) + sum((up(sol["cols"][n]) / (arb(Sstar) - n) for n in low), arb(0))
    slo = arb(Sstar) - 8
    high = sum((up(sol["cols"][n]) for n in sol["cols"] if n > 40), arb(0)) + sol["Delta"]
    th = D.th
    Z1 = PI * (1 - th) * (-PI * (1 - th) * slo).exp()
    for mm, e in zip(D.ue, D.ent):
        Z1 += high * mm * PI * e[3]                       # derivative of the high part of r
    for mm, e in zip(hd.var, D.ent):
        Z1 += mm * e[0] * PI * e[1] * (-e[2] * slo).exp()  # derivative of K r
    rhs = supR + Z1 / kD
    k = arb(C.Q_(kappa))
    require(Ee > 0 and Eo > 0 and (Ee * Eo - (k * rhs) ** 2).lower() > 0,
            f"tail: E_e E_o = {(Ee * Eo).str(5)}, (kappa bound)^2 = {((k * rhs) ** 2).str(5)}")
    log(f"tail s >= {Sstar}: E_e >= {Ee.lower().str(5)}, E_o >= {Eo.lower().str(5)}, sup|R|+sup|Z'|/kD <= {rhs.upper().str(5)}")


def main():
    ctx.prec = 200
    path, kappa = sys.argv[1], sys.argv[2]
    cert = json.load(open(path))
    Acert = json.load(open(os.path.join(CERT, cert["lll_certificate"])))
    try:
        require(cert["problem"] == "coupling" and cert["P"] == P and cert["R"] == RES, "certificate type")
        require(C.Q_(cert["theta"]) == C.Q_(Acert["theta"]), "dampings differ")
        D = build_D(cert, int(cert["M"]))
        require(D.M >= 80, "M too small")
        for dep, ep in zip(cert["endpoints"], Acert["endpoints"]):
            require(C.Q_(dep["alpha"]) == C.Q_(ep["alpha"]), "alpha mismatch")
            log(f"==== alpha = {dep['alpha']}, kappa = {kappa}")
            sol = solve_D(D, dep)
            hd = HD(D, sol)
            log(f"H_D(0) = {hd.taylor(fmpq(0))[0].str(10)}  (theta_3^2 = "
                f"{(PI.sqrt() / arb(fmpq(3, 4)).gamma() ** 2).str(10)})")
            pr, alpha, theta = problem_lll(Acert, ep)
            check(pr, hd, kappa)
            check_tail(pr, hd, D, sol, kappa)
            log(f"alpha = {dep['alpha']}: F_e F_o >= ({kappa})^2 H_D^2 certified")
    except Rejected as e:
        print("VERIFICATION FAILED:", e)
        return 1
    al = [ep["alpha"] for ep in cert["endpoints"]]
    print(f"ALL CHECKS PASSED: kappa = {kappa} for alpha' in [{al[0]}, {al[-1]}]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
