"""Ball-arithmetic certification of the sign conditions for the interpolation systems (generic part,
used by verify_lll.py and verify_bilayer.py).

Notation (s = |x|^2 >= 0, Fourier transform with exp(-2 pi i x.xi) on R^2).
  Block b: residues R_b modulo P_b, k_b = |R_b|, tau_b = 2 k_b / P_b, damping theta_b and dual
  damping theta'_b.  Pi_b(s) = prod_{r in R_b} (2 sin(pi (s-r)/P_b))^2 = sum_{|l|<=k_b} p_l e^{pi i t_l s},
  t_l = 2 l / P_b.  A coefficient list a = (C; (c_n, d_n)) defines
      p_a(s) = Pi_b(s) [ C + sum_n c_n/(s-n)^2 + d_n/(s-n) ] = Re int_[0,tau_b] e^{pi i t s} d nu_a(t),
      K p_a(s) = Re int lambda(t) e^{pi i z(t) s} d nu_a(t),
      lambda = 1/(theta_b - i t),   z = -1/(t + i theta_b) - i theta'_b ,
  and e^{-pi theta_b |x|^2} p_a(|x|^2) has Fourier transform e^{-pi theta'_b |xi|^2} K p_a(|xi|^2).
  Unknown functions  F_a = sigma_a p_a + sum_b C_ab K p_b + g_a   (g_a: explicit target),
  required:          F_a(n) = F_a'(n) = 0 on the node set N_a = {n > 0 : n mod P_a in R_a},
                     F_a > 0 on [0, infinity) \\ N_a.
The program proves that the infinite interpolation system has a unique summable solution near the
reference coefficients of the certificate, and that this exact solution satisfies F_a > 0 off N_a.
The targets may depend on a parameter delta, |delta| <= w, expanded to order J.
Nothing in a certificate is trusted: every property used is recomputed here in ball arithmetic.
"""
import sys
import time
from fractions import Fraction
from flint import arb, acb, arb_mat, acb_mat, fmpq, ctx

ctx.prec = 200

T0 = time.time()


def log(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, flush=True)


class Rejected(Exception):
    pass


def require(cond, msg):
    """cond must be certainly true"""
    if not cond:
        log("FAIL:", msg)
        raise Rejected(msg)


def Q_(x):
    if isinstance(x, fmpq):
        return x
    f = Fraction(x)
    return fmpq(f.numerator, f.denominator)


def fl(q):
    return float(Fraction(int(q.p), int(q.q)))


PI = arb.pi()
I = acb(0, 1)


def fact(k, _c=[arb(1)]):
    while len(_c) <= k:
        _c.append(_c[-1] * len(_c))
    return _c[k]


def up(x):
    return x.abs_upper()


class Block:
    def __init__(self, name, P, R, free_nodes, theta, theta_dual, M, Nq, subw):
        self.name, self.P = name, int(P)
        self.R = [Q_(r) for r in R]
        require(len(set(self.R)) == len(self.R) and all(0 <= r < self.P for r in self.R), f"{name}: residues")
        self.k = k = len(self.R)
        self.tau = fmpq(2 * k, self.P)
        self.theta, self.theta_dual = Q_(theta), Q_(theta_dual)
        th, th2 = self.theta, self.theta_dual
        require(th > 0 and th2 > 0, f"{name}: damping parameters")
        nodes = []
        for j in range(int(M // self.P) + 2):
            for r in self.R:
                n = fmpq(j * self.P) + r
                if 0 < n <= M:
                    nodes.append(n)
        self.nodes = sorted(nodes, key=fl)
        self.free = [Q_(x) for x in free_nodes]
        for n in self.free:
            require(self.residue(n) is not None and not (0 < n), f"{name}: free node {n} must be a zero of Pi, <= 0")
        require(len(set(self.free)) == len(self.free), f"{name}: repeated free node")
        self.allnodes = self.free + self.nodes
        self._sine_coefficients()
        self._node_constants()
        # quadrature order: error factor 4^-Nq times exp(pi M R) with disc radius R <= 2 subw
        hmax = min(subw, fmpq(2, self.P)) / 2
        need = int(float(((arb(80) + PI * M * 2 * arb(hmax)) / arb(4).log()).mid())) + 2
        self._quadrature(min(Nq, need), subw)
        self._kernel_bounds()
        self._piece_bounds()

    def residue(self, n):
        for r in self.R:
            q = (n - r) / self.P
            if int(q.q) == 1:
                return r
        return None

    def Pi(self, s):
        out = arb(1)
        for r in self.R:
            out *= (2 * (PI * (s - arb(r)) / self.P).sin()) ** 2
        return out

    def _sine_coefficients(self):
        old = ctx.prec
        ctx.prec = max(old, 300)          # the convolution cancels heavily when there are many residues
        try:
            self._sine_coefficients_hp()
        finally:
            ctx.prec = old

    def _sine_coefficients_hp(self):
        poly = [acb(1)]
        for r in self.R:
            e = (2 * I * PI * arb(r / self.P)).exp()
            fac = [-e, acb(2), -e.conjugate()]
            new = [acb(0)] * (len(poly) + 2)
            for i1, x in enumerate(poly):
                for i2, y in enumerate(fac):
                    new[i1 + i2] += x * y
            poly = new
        k = self.k
        self.pl = {l: poly[l + k] for l in range(-k, k + 1)}
        self.tl = [fmpq(2 * l, self.P) for l in range(k + 1)]
        for s in (arb("0.3137"), arb("7.771")):
            v = sum((self.pl[l] * (I * PI * arb(fmpq(2 * l, self.P)) * s).exp() for l in range(-k, k + 1)), acb(0))
            require(up(v.real - self.Pi(s)) < arb("1e-30") and up(v.imag) < arb("1e-30"), "sine product expansion")
        ab = [abs(self.pl[l]) for l in range(k + 1)]
        self.abs_pl = ab
        Vcc = PI ** 2 * sum((ab[l] * arb(self.tl[l]) ** 2 for l in range(1, k + 1)), arb(0))
        Vd = 2 * PI * sum((ab[l] * arb(self.tl[l]) for l in range(1, k + 1)), arb(0))
        self.Vmax = Vcc.max(Vd)
        self.V0 = ab[0] + 2 * sum(ab[1:], arb(0))

    def _node_constants(self):
        """omega, gamma : Pi(n+u) = omega u^2 (1 + gamma u + O(u^2)); barrier kappa"""
        P = self.P
        cst = {}
        for a in self.R:
            om = (2 * PI / P) ** 2
            ga = arb(0)
            for d in self.R:
                if d != a:
                    x = PI * arb((a - d) / P)
                    om *= (2 * x.sin()) ** 2
                    ga += x.cos() / x.sin()
            cst[a] = (om, ga * 2 * PI / P)
            require(om > 0, "omega")
        self.cst = cst
        # barrier Pi(s) >= kappa (s-m)^2, m the nearest zero (log-concavity on half gaps)
        rs = sorted(self.R, key=fl)
        kap = None
        maxgap = fmpq(0)
        mingap = None
        for i, a in enumerate(rs):
            b = rs[(i + 1) % len(rs)] + (P if i + 1 == len(rs) else 0)
            gap = b - a
            maxgap = gap if gap > maxgap else maxgap
            mingap = gap if mingap is None or gap < mingap else mingap
            mid = self.Pi(arb(a + gap / 2)) / arb(gap / 2) ** 2
            for v in (mid, cst[a][0], cst[rs[(i + 1) % len(rs)]][0]):
                kap = v if kap is None else kap.min(v)
        require(kap > 0, "barrier constant")
        self.kappa = kap.lower()
        self.maxgap, self.mingap = maxgap, mingap

    def node_const(self, n):
        return self.cst[self.residue(n)]

    def _quadrature(self, Nq, subw):
        gl = [arb.legendre_p_root(Nq, i, weight=True) for i in range(Nq)]
        self.Nq = Nq
        self.pieces = []          # (mid, half width, first index, j)
        T, W, J = [], [], []
        for j in range(1, self.k + 1):
            a, b = self.tl[j - 1], self.tl[j]
            m = 1
            while (b - a) / m > subw:
                m += 1
            for i in range(m):
                lo = a + (b - a) * i / m
                h = (b - a) / (2 * m)
                mid = lo + h
                self.pieces.append((mid, h, len(T), j))
                for x, w in gl:
                    T.append(arb(mid) + arb(h) * x)
                    W.append(arb(h) * w)
                    J.append(j)
        self.nquad = len(T)
        self.TQ, self.WQ, self.JQ = T, W, J
        self.T = T + [arb(t) for t in self.tl]          # quadrature points then atoms
        self.NT = len(self.T)
        th, th2 = arb(self.theta), arb(self.theta_dual)
        self.lam = [1 / (th - I * t) for t in self.T]
        self.z = [-1 / (t + I * th) - I * th2 for t in self.T]

    def _kernel_bounds(self):
        """lambda_max, z_max >= sup |lambda|, |z| and q_min <= inf pi Im z on [0, tau]"""
        th, th2 = arb(self.theta), arb(self.theta_dual)
        N = 400
        lm = zm = arb(0)
        qm = None
        for i in range(N):
            h = self.tau / (2 * N)
            t = acb(arb(h * (2 * i + 1), h))
            lam = 1 / (th - I * t)
            z = -1 / (t + I * th) - I * th2
            lm = lm.max(up(lam))
            zm = zm.max(up(z))
            q = (PI * z.imag).lower()
            qm = q if qm is None else qm.min(q)
        self.lmax, self.zmax, self.qmin = lm.upper(), zm.upper(), qm.lower()
        require(self.qmin > 0, f"{self.name}: kernel does not decay")
        # bounds on the square  |Re t - mid| <= R, |Im t| <= R  containing the disc of the quadrature error.
        # With t = a + i b, u = b + theta >= theta - R > 0:  |t + i theta| >= u,
        # Im z = u/(a^2+u^2) - theta', and u -> u/(a^2+u^2) is unimodal, so its minimum over the
        # range of u is attained at an end point; it decreases with |a|.
        self.disc = []
        for mid, h, i0, j in self.pieces:
            R = 2 * h
            require(arb(R) < th, "quadrature disc reaches the pole")
            umin, umax = th - arb(R), th + arb(R)
            A = arb(mid) + arb(R)
            lam = 1 / umin
            z = 1 / umin + th2
            fmin = (umin / (A * A + umin * umin)).min(umax / (A * A + umax * umax))
            neg = (th2 - fmin).upper().max(arb(0))
            self.disc.append((lam.upper(), z.upper(), neg))
        # column bounds of the densities on the discs : unit c_n, unit d_n (factor e^{pi |n| R} apart)
        self.dsup = []
        for mid, h, i0, j in self.pieces:
            R = 2 * h
            s1 = sum((self.abs_pl[l] * PI * (up(arb(self.tl[l] - mid)) + arb(R)) for l in range(j, self.k + 1)), arb(0))
            s2 = sum((self.abs_pl[l] for l in range(j, self.k + 1)), arb(0))
            self.dsup.append((2 * PI * s1, 2 * PI * s2))

    # ------------------------------------------------------------------ piecewise bounds
    def _piece_bounds(self):
        """the measure of a coefficient list, piece by piece.  entries: (lambda_max, z_max, q_min, t_max);
        cm, dm: total variation per unit |c_n|, |d_n|;  am: per unit |C|"""
        th, th2 = arb(self.theta), arb(self.theta_dual)
        ent, cm, dm, am = [], [], [], []
        for mid, h, i0, j in self.pieces:
            lo, hi = arb(mid - h), arb(mid + h)
            lam = (1 / (th * th + lo * lo).sqrt()).upper()
            z = -1 / (acb(arb(mid, h)) + I * th) - I * th2
            q = (PI * (th / (th * th + hi * hi) - th2)).lower()
            ent.append((lam, up(z), q, hi.upper()))
            ln = 2 * arb(h)
            cm.append((2 * PI ** 2 * sum((self.abs_pl[l] * (arb(self.tl[l]) - arb(mid)) for l in range(j, self.k + 1)), arb(0)) * ln).upper())
            dm.append((2 * PI * sum((self.abs_pl[l] for l in range(j, self.k + 1)), arb(0)) * ln).upper())
            am.append(arb(0))
        for l in range(self.k + 1):
            t = arb(self.tl[l])
            z = -1 / (acb(t) + I * th) - I * th2
            ent.append(((1 / (th * th + t * t).sqrt()).upper(), up(z), (PI * z.imag).lower(), t.upper()))
            cm.append(arb(0))
            dm.append(arb(0))
            am.append(((1 if l == 0 else 2) * self.abs_pl[l]).upper())
        self.ent, self.cm, self.dm, self.am = ent, cm, dm, am
        self.unit = [x.max(y) for x, y in zip(cm, dm)]
        for e in ent:
            require(e[2] > 0, f"{self.name}: kernel does not decay")

    def masses(self, l1c, l1d, C):
        return [(l1c * a + l1d * b + C * c).upper() for a, b, c in zip(self.cm, self.dm, self.am)]

    def Kbound(self, mass, k, s):
        """sup over s' >= s of |d^k/ds^k K p| for a measure with the given piece masses"""
        return sum((m * e[0] * (PI * e[1]) ** k * (-e[2] * s).exp() for m, e in zip(mass, self.ent)), arb(0))

    def pbound(self, mass, k):
        return sum((m * (PI * e[3]) ** k for m, e in zip(mass, self.ent)), arb(0))

    # ------------------------------------------------------------------ masses
    def mass_matrix(self, nodes):
        """rows: spectral points; columns: c_n (nodes), d_n (nodes), C"""
        K0 = len(nodes)
        rows = []
        al = {}
        be = {}
        for j in range(1, self.k + 1):
            for i, n in enumerate(nodes):
                sa, sb = acb(0), acb(0)
                for l in range(j, self.k + 1):
                    v = self.pl[l] * (I * PI * arb(self.tl[l] * n)).exp()
                    sa += v
                    sb += v * arb(self.tl[l])
                al[j, i], be[j, i] = sa, sb
        for q in range(self.nquad):
            t, w, j = self.TQ[q], self.WQ[q], self.JQ[q]
            row = [None] * (2 * K0 + 1)
            for i, n in enumerate(nodes):
                ph = 2 * PI * w * (-I * PI * t * arb(n)).exp()
                row[i] = ph * (-PI) * (be[j, i] - t * al[j, i])
                row[K0 + i] = ph * I * al[j, i]
            row[2 * K0] = acb(0)
            rows.append(row)
        for l in range(self.k + 1):
            row = [acb(0)] * (2 * K0 + 1)
            row[2 * K0] = (1 if l == 0 else 2) * self.pl[l]
            rows.append(row)
        return acb_mat(rows)

    def variation(self, l1, const):
        return self.Vmax * l1 + self.V0 * const


class Problem:
    def __init__(self, blocks, coupling, sigma, target, M, Sstar, nlow, K=24, J=0, width=0):
        self.blocks = blocks
        self.names = list(blocks)
        self.C = coupling
        self.sigma = sigma
        self.g = target
        self.M, self.Sstar, self.nlow, self.K, self.J = M, Q_(Sstar), Q_(nlow), K, J
        self.w = arb(Q_(width))
        require(J == 0 or self.w > 0, "parameter width")

    # ------------------------------------------------------------------ system
    def interpolation(self, free, ref, cache=None):
        """free[j][b] = dict(c=[..], d=[..], C=..) exact rationals; ref[j][b] = dict(c=[hex], d=[hex])"""
        B, names, J = self.blocks, self.names, self.J
        for b in names:
            require(len(B[b].nodes) > 0, "no nodes")
            for j in range(J + 1):
                require(len(ref[j][b]["c"]) == len(B[b].nodes) and len(ref[j][b]["d"]) == len(B[b].nodes),
                        "reference list length")
                require(len(free[j][b]["c"]) == len(B[b].free) and len(free[j][b]["d"]) == len(B[b].free),
                        "free data length")
        cache = {} if cache is None else cache
        if "W" not in cache:
            cache["W"] = {b: B[b].mass_matrix(B[b].allnodes) for b in names}
            log("mass matrices built")
        W = cache["W"]
        # coefficient vectors (free + reference) and their masses
        coef, mass = [], []
        for j in range(J + 1):
            cj, mj = {}, {}
            for b in names:
                c = [arb(Q_(x)) for x in free[j][b]["c"]] + [arb(float.fromhex(x)) for x in ref[j][b]["c"]]
                d = [arb(Q_(x)) for x in free[j][b]["d"]] + [arb(float.fromhex(x)) for x in ref[j][b]["d"]]
                C = arb(Q_(free[j][b]["C"]))
                cj[b] = (c, d, C)
                v = acb_mat([[x] for x in c + d + [C]])
                mj[b] = W[b] * v
                mj[b] = [mj[b][q, 0] for q in range(B[b].NT)]
            coef.append(cj)
            mass.append(mj)
        self.coef, self.mass = coef, mass
        # jets of K p_b at the finite nodes of block a, with quadrature error
        sizes = {b: len(B[b].nodes) for b in names}
        off = {}
        n_un = 0
        for b in names:
            off[b] = n_un
            n_un += 2 * sizes[b]
        ncol_free = sum(2 * len(B[b].free) + 1 for b in names)
        if "sys" not in cache:
            L = [[arb(0)] * n_un for _ in range(n_un)]
            for i in range(n_un):
                L[i][i] = arb(1)
            Mf = [[arb(0)] * ncol_free for _ in range(n_un)]
            offf = {}
            m = 0
            for b in names:
                offf[b] = m
                m += 2 * len(B[b].free) + 1
            for a in names:
                Ba = B[a]
                for b, cab in self.C[a].items():
                    Bb = B[b]
                    A0 = [[Bb.lam[q] * (I * PI * Bb.z[q] * arb(n)).exp() for q in range(Bb.NT)] for n in Ba.nodes]
                    A1 = [[A0[r][q] * I * PI * Bb.z[q] for q in range(Bb.NT)] for r in range(len(Ba.nodes))]
                    V0 = acb_mat(A0) * W[b]
                    V1 = acb_mat(A1) * W[b]
                    na, nb, nf = sizes[a], len(Bb.allnodes), len(Bb.free)
                    fac = self.sigma[a] * arb(cab)
                    for r, n in enumerate(Ba.nodes):
                        om, ga = Ba.node_const(n)
                        e0 = [arb(0)] * (2 * nb + 1)
                        e1 = [arb(0)] * (2 * nb + 1)
                        base0 = [arb(0), arb(0)]
                        base1 = [arb(0), arb(0)]
                        for ip, (mid, h, i0, jj) in enumerate(Bb.pieces):
                            lm, zm, neg = Bb.disc[ip]
                            s = 8 * arb(h) * arb(4) ** (-Bb.Nq) * lm * (PI * arb(n) * neg).exp()
                            base0[0] += s * Bb.dsup[ip][0]
                            base0[1] += s * Bb.dsup[ip][1]
                            base1[0] += s * Bb.dsup[ip][0] * PI * zm
                            base1[1] += s * Bb.dsup[ip][1] * PI * zm
                        Rq = 2 * max((pc[1] for pc in Bb.pieces), key=fl)
                        for col in range(2 * nb):
                            node = Bb.allnodes[col % nb]
                            g = (PI * arb(abs(node)) * arb(Rq)).exp()
                            kind = 0 if col < nb else 1
                            e0[col] = (base0[kind] * g).upper()
                            e1[col] = (base1[kind] * g).upper()
                        for col in range(2 * nb + 1):
                            v = V0[r, col].real + arb(0, e0[col])
                            dv = V1[r, col].real + arb(0, e1[col])
                            j0 = fac * v / om
                            j1 = fac * (dv - ga * v) / om
                            if col == 2 * nb:
                                tgt, cc = Mf, offf[b] + 2 * nf
                            else:
                                kind, i = (0, col) if col < nb else (1, col - nb)
                                if i < nf:
                                    tgt, cc = Mf, offf[b] + kind * nf + i
                                else:
                                    tgt, cc = L, off[b] + kind * sizes[b] + (i - nf)
                            tgt[off[a] + r][cc] += j0
                            tgt[off[a] + na + r][cc] += j1
            log(f"system matrix built, size {n_un}")
            Lm = arb_mat(L)
            Linv = Lm.inv()

            def col_norm(Mx):
                best = arb(0)
                for c in range(Mx.ncols()):
                    s = sum((abs(Mx[r, c]) for r in range(Mx.nrows())), arb(0)).upper()
                    best = best.max(s)
                return best.upper()

            N = col_norm(Linv)
            require(N.is_finite() and N < 10000, "finite block not invertible")
            log("||(finite block)^-1||_1 <=", N.str(8))
            # ---------------- tail operator bounds
            cache["sys"] = (Mf, Lm, N)
        Mf, Lm, N = cache["sys"]
        # ---------------- tail operator bounds
        def colsum(a, b, mass, m0):
            """sum over the nodes n > m0 of block a of the jet of C_ab K p, for a measure of block b"""
            Ba, Bb = B[a], B[b]
            tot = arb(0)
            for r in Ba.R:
                om, ga = Ba.cst[r]
                first = fmpq(int(((arb(m0) - arb(r)) / Ba.P).floor().unique_fmpz()) + 1) * Ba.P + r
                while first <= m0 or not first > 0:
                    first += Ba.P
                assert first > m0
                g1 = 1 + up(ga)
                for mm, e in zip(mass, Bb.ent):
                    tot += mm * e[0] * (g1 + PI * e[1]) / om * (-e[2] * arb(first)).exp() / (1 - (-e[2] * Ba.P).exp())
            return (up(arb(self.C[a][b])) * tot).upper()

        S = arb(0)
        delta = arb(0)
        for b in names:
            s_c = arb(0)
            s_d = arb(0)
            t_c = arb(0)
            t_d = arb(0)
            for a in names:
                if b not in self.C[a]:
                    continue
                s_c += colsum(a, b, B[b].cm, 0)
                s_d += colsum(a, b, B[b].dm, 0)
                t_c += colsum(a, b, B[b].cm, self.M)
                t_d += colsum(a, b, B[b].dm, self.M)
            S = S.max(s_c.upper()).max(s_d.upper())
            delta = delta.max(t_c.upper()).max(t_d.upper())

        def refmass(j, b):
            c, d, C = coef[j][b]
            return sum((up(x) for x in c), arb(0)), sum((up(x) for x in d), arb(0)), up(C)

        rT = arb(0)
        rF = arb(0)
        for j in range(J + 1):
            f = []
            x = []
            for b in names:
                nf = len(B[b].free)
                c, d, C = coef[j][b]
                f += c[:nf] + d[:nf] + [C]
                x += c[nf:] + d[nf:]
            jg = [arb(0)] * n_un
            sg = [0] * n_un
            for a in names:
                Ba = B[a]
                for r, n in enumerate(Ba.nodes):
                    om, ga = Ba.node_const(n)
                    t = self.g.taylor(a, n, 1, j)
                    jg[off[a] + r] = t[0] / om
                    jg[off[a] + sizes[a] + r] = (t[1] - ga * t[0]) / om
                    sg[off[a] + r] = sg[off[a] + sizes[a] + r] = self.sigma[a]
            res = arb_mat([[-sg[i] * jg[i]] for i in range(n_un)]) \
                - arb_mat(Mf) * arb_mat([[v] for v in f]) - Lm * arb_mat([[v] for v in x])
            nr = sum((abs(res[i, 0]) for i in range(n_un)), arb(0))
            rF += self.w ** j * nr if j else nr
            kt = arb(0)
            for b in names:
                mass = B[b].masses(*refmass(j, b))
                for a in names:
                    if b in self.C[a]:
                        kt += colsum(a, b, mass, self.M)
            rT += self.w ** j * kt if j else kt
        # parameter remainder at the finite nodes, and targets beyond M
        if J or self.g.has_param:
            for a in names:
                Ba = B[a]
                for n in Ba.nodes:
                    om, ga = Ba.node_const(n)
                    r0 = self.g.param_rem(a, n, arb(0), 0)
                    r1 = self.g.param_rem(a, n, arb(0), 1)
                    rF += r0 / om * (1 + up(ga)) + r1 / om
        for a in names:
            rT += self.g.jet_tail(a, B[a], self.M)
        rF, rT = rF.upper(), rT.upper()
        denom = 1 - delta - delta * N * S
        require(denom > arb("0.5"), "Schur complement not small")
        uT = ((rT + delta * N * rF) / denom).upper()
        uF = (N * (rF + S * uT)).upper()
        Delta = (uF + uT).upper()
        log(f"operator bounds: S <= {S.str(5)}, delta <= {delta.str(5)}")
        log(f"residual: finite {rF.str(5)}, tail {rT.str(5)};  l1 distance to exact solution <= {Delta.str(5)}")
        require(Delta < arb("1e-6"), "correction too large")
        self.Delta = Delta
        # piece masses of the exact lists (all parameter values), per block
        self.var = {}
        for b in names:
            Bb = B[b]
            tot = [(Delta * u).upper() for u in Bb.unit]
            for j in range(J + 1):
                fac = self.w ** j if j else arb(1)
                for i, m in enumerate(Bb.masses(*refmass(j, b))):
                    tot[i] = (tot[i] + fac * m).upper()
            self.var[b] = tot
        self._prepare_taylor()

    # ------------------------------------------------------------------ Taylor expansions
    def _prepare_taylor(self):
        K = self.K
        self.AM, self.BM = {}, {}
        for b in self.names:
            Bb = self.blocks[b]
            rows, rowsK = [], []
            cur = [acb(1)] * Bb.NT
            curK = list(Bb.lam)
            for k in range(K + 1):
                rows.append(cur)
                rowsK.append(curK)
                cur = [cur[q] * I * PI * Bb.T[q] / (k + 1) for q in range(Bb.NT)]
                curK = [curK[q] * I * PI * Bb.z[q] / (k + 1) for q in range(Bb.NT)]
            self.AM[b], self.BM[b] = acb_mat(rows), acb_mat(rowsK)
        self._cache = {}
        # quadrature error data: sum over unit coefficients of the reference lists
        self.Dsum = {}
        for j in range(self.J + 1):
            for b in self.names:
                Bb = self.blocks[b]
                Rq = 2 * max((pc[1] for pc in Bb.pieces), key=fl)
                c, d, C = self.coef[j][b]
                ex = [(PI * arb(abs(n)) * arb(Rq)).exp() for n in Bb.allnodes]
                sc = sum((up(c[i]) * ex[i] for i in range(len(ex))), arb(0))
                sd = sum((up(d[i]) * ex[i] for i in range(len(ex))), arb(0))
                self.Dsum[j, b] = [(Bb.dsup[ip][0] * sc + Bb.dsup[ip][1] * sd).upper() for ip in range(len(Bb.pieces))]

    def block_taylor(self, b, c, order_needed=None):
        """Taylor coefficients at c of p_b and K p_b for each parameter order (reference lists + free data),
        widened by the quadrature error and by the correction to the exact solution"""
        key = (b, int(c.p), int(c.q))
        if key in self._cache:
            return self._cache[key]
        Bb = self.blocks[b]
        K, J = self.K, self.J
        ca = arb(c)
        e1 = [(I * PI * t * ca).exp() for t in Bb.T]
        e2 = [(I * PI * z * ca).exp() for z in Bb.z]
        va = acb_mat([[self.mass[j][b][q] * e1[q] for j in range(J + 1)] for q in range(Bb.NT)])
        vb = acb_mat([[self.mass[j][b][q] * e2[q] for j in range(J + 1)] for q in range(Bb.NT)])
        A1 = self.AM[b] * va
        B1 = self.BM[b] * vb
        P = [[None] * (K + 1) for _ in range(J + 1)]
        KP = [[None] * (K + 1) for _ in range(J + 1)]
        # quadrature error
        qa, qb = [], []
        for ip, (mid, h, i0, jj) in enumerate(Bb.pieces):
            R = 2 * h
            lm, zm, neg = Bb.disc[ip]
            base = 8 * arb(h) * arb(4) ** (-Bb.Nq)
            qa.append((base * (PI * ca * arb(R)).exp(), PI * (arb(mid) + arb(R))))
            qb.append((base * lm * (PI * ca * neg).exp(), PI * zm))
        for j in range(J + 1):
            D = self.Dsum[j, b]
            for k in range(K + 1):
                ea = sum((qa[ip][0] * qa[ip][1] ** k * D[ip] for ip in range(len(D))), arb(0)) / fact(k)
                eb = sum((qb[ip][0] * qb[ip][1] ** k * D[ip] for ip in range(len(D))), arb(0)) / fact(k)
                if j == 0:
                    ea += Bb.pbound(Bb.unit, k) * self.Delta / fact(k)
                    eb += Bb.Kbound(Bb.unit, k, ca.max(arb(0))) * self.Delta / fact(k)
                P[j][k] = A1[k, j].real + arb(0, ea.upper())
                KP[j][k] = B1[k, j].real + arb(0, eb.upper())
        self._cache[key] = (P, KP)
        return P, KP

    def H_taylor(self, a, c):
        """Taylor coefficients of F_a - g_a (the part given by the solution), per parameter order"""
        K, J = self.K, self.J
        P, _ = self.block_taylor(a, c)
        kp = {b: self.block_taylor(b, c)[1] for b in self.C[a]}
        out = []
        for j in range(J + 1):
            row = []
            for k in range(K + 1):
                v = self.sigma[a] * P[j][k]
                for b, cab in self.C[a].items():
                    v += arb(cab) * kp[b][j][k]
                row.append(v)
            out.append(row)
        return out

    def F_taylor(self, a, c):
        H = self.H_taylor(a, c)
        out = []
        for j in range(self.J + 1):
            g = self.g.taylor(a, c, self.K, j)
            out.append([h + x for h, x in zip(H[j], g)])
        return out

    def deriv_sup(self, a, m, s_lo):
        """sup over s >= s_lo of |d^m/ds^m| of the band-limited and K parts of the exact F_a"""
        v = self.blocks[a].pbound(self.var[a], m)
        for b, cab in self.C[a].items():
            v += up(arb(cab)) * self.blocks[b].Kbound(self.var[b], m, s_lo)
        return v

    def remainder(self, a, c, rho, m):
        """sup over the cell of |F_a^(m)| for the exact solution (all delta)"""
        lo = arb(c) - arb(rho)
        lo = lo.max(arb(0))
        return (self.deriv_sup(a, m, lo) + self.g.deriv_sup(a, c, rho, m)).upper()

    def _endpoints(self, f, k):
        """k-th Taylor coefficient of F_0 + sigma w F_1 for sigma = +1, -1 (exact part of the dependence on
        delta to first order)"""
        if self.J == 0:
            return [f[0][k]]
        return [f[0][k] + self.w * f[1][k], f[0][k] - self.w * f[1][k]]

    def lower_value(self, a, c, rho):
        """lower bound of F_a on [c-rho, c+rho] for all |delta| <= w.  F is linear in delta to first order,
        so the first order part is minimised at delta = +-w; the quadratic Taylor polynomial in s is
        minimised exactly (or through its end points), all other terms are bounded in modulus"""
        f = self.F_taylor(a, c)
        r = arb(rho)
        K = self.K
        low = None
        for f0, f1, f2 in zip(*(self._endpoints(f, k) for k in (0, 1, 2))):
            if f2 > 0:
                if abs(f1) < 2 * f2 * r:              # certainly an interior minimum
                    v = f0 - f1 * f1 / (4 * f2)
                elif abs(f1) >= 2 * f2 * r:           # certainly at an end point
                    v = f0 - abs(f1) * r + f2 * r * r
                else:                                 # undecided: valid since f2 > 0
                    v = f0 - abs(f1) * r
            elif f2 < 0:                              # concave: end points
                v = f0 - abs(f1) * r + f2 * r * r
            else:
                v = f0 - abs(f1) * r - abs(f2) * r * r
            low = v.lower() if low is None else low.min(v.lower())
        s = arb(0)
        p = r * r
        for k in range(3, K + 1):
            p *= r
            s += up(f[0][k]) * p
        for j in range(1, self.J + 1):
            p = arb(1)
            t = arb(0)
            for k in range(K + 1):
                if j > 1 or k > 2:
                    t += up(f[j][k]) * p
                p *= r
            s += self.w ** j * t
        rem = self.remainder(a, c, rho, K + 1) * r ** (K + 1) / fact(K + 1)
        pr = self.g.param_rem(a, c, r, 0) if self.g.has_param else arb(0)
        return (low - s - rem - pr).lower(), f[0][0]

    def lower_second(self, a, c, rho):
        """lower bound of F_a'' on the cell, for all |delta| <= w"""
        f = self.F_taylor(a, c)
        r = arb(rho)
        K = self.K
        low = None
        for f2, f3 in zip(*(self._endpoints(f, k) for k in (2, 3))):
            v = (2 * f2 - 6 * abs(f3) * r).lower()
            low = v if low is None else low.min(v)
        s = arb(0)
        p = r
        for k in range(4, K + 1):
            p *= r
            s += k * (k - 1) * up(f[0][k]) * p
        for j in range(1, self.J + 1):
            p = arb(1)
            t = arb(0)
            for k in range(2, K + 1):
                if j > 1 or k > 3:
                    t += k * (k - 1) * up(f[j][k]) * p
                p *= r
            s += self.w ** j * t
        rem = self.remainder(a, c, rho, K + 1) * r ** (K - 1) / fact(K - 1)
        pr = self.g.param_rem(a, c, r, 2) if self.g.has_param else arb(0)
        return (low - s - rem - pr).lower()

    # ------------------------------------------------------------------ sign conditions
    def positivity(self, a, lo_start, stats):
        Ba = self.blocks[a]
        Sstar = self.Sstar
        nodes = [n for n in Ba.nodes if n - fmpq(1, 4) < Sstar]
        require(fmpq(self.M) > Sstar + Ba.maxgap, "M too small for the compact range")
        prev = Q_(lo_start)
        for n in nodes:
            rho = fmpq(1, 4)
            while True:
                lb = self.lower_second(a, n, rho)
                if lb > 0:
                    break
                require(rho > fmpq(1, 64), f"F_{a}: second derivative not certified near node {fl(n)}")
                rho = rho / 2
            stats["nodes"] += 1
            if stats["minnode"] is None or lb < stats["minnode"][0]:
                stats["minnode"] = (lb, fl(n))
            if n - rho > prev:
                self.regular(a, prev, n - rho, stats)
            prev = n + rho
        if prev < Sstar:
            self.regular(a, prev, Sstar, stats)

    def regular(self, a, lo, hi, stats):
        # initial subdivision into cells of length <= 1/2
        n = 1
        while (hi - lo) / n > fmpq(1, 2):
            n += 1
        stack = [(lo + (hi - lo) * i / n, lo + (hi - lo) * (i + 1) / n) for i in range(n)][::-1]
        while stack:
            x, y = stack.pop()
            c, rho = (x + y) / 2, (y - x) / 2
            s0 = self.g.singular(a)
            if s0 is not None and rho > (c - s0) / 2:
                stack += [(c, y), (x, c)]
                continue
            lb, f0 = self.lower_value(a, c, rho)
            if lb > 0:
                stats["cells"] += 1
                if stats["cells"] % 100 == 0:
                    log(f"    F_{a}: {stats['cells']} cells, at s = {fl(c):.3f}")
                if stats["mincell"] is None or lb < stats["mincell"][0]:
                    stats["mincell"] = (lb, fl(c))
                continue
            require(not (f0 < 0), f"F_{a}: NEGATIVE value at s = {fl(c):.6f}: {f0.str(5)}")
            require(rho > fmpq(1, 2 ** 12), f"F_{a}: cell not certified near s = {fl(c):.6f} (value {f0.str(5)})")
            stack += [(c, y), (x, c)]

    def _Rlower(self, a):
        """R(s) = C + sum_{n <= nlow} c_n/(s-n)^2 + d_n/(s-n), with u = 1/s:
        C + sum c_n u^2/(1-n u)^2 + d_n u/(1-n u).  Mean value form on pieces of [0, 1/S*]."""
        Ba = self.blocks[a]
        J = self.J
        sig = self.sigma[a]
        low = [i for i, n in enumerate(Ba.allnodes) if n <= self.nlow]
        nodes = [arb(Ba.allnodes[i]) for i in low]
        data = []
        for j in range(J + 1):
            c, d, C = self.coef[j][a]
            data.append(([c[i] for i in low], [d[i] for i in low], C))
        umax = fmpq(1) / self.Sstar

        def piece(lo, hi):
            u0, h = (lo + hi) / 2, (hi - lo) / 2
            x = arb(u0)
            box = arb(u0, h)
            inv0 = [1 / (1 - n * x) for n in nodes]
            inv1 = [1 / (1 - n * box) for n in nodes]
            val, der = [], []
            for c, d, C in data:
                v = C
                for ci, di, q in zip(c, d, inv0):
                    z = x * q
                    v += ci * z * z + di * z
                dv = arb(0)
                for ci, di, q in zip(c, d, inv1):
                    dv += 2 * ci * box * q ** 3 + di * q * q
                val.append(v)
                der.append(up(dv) * arb(h))
            ends = [sig * val[0]] if J == 0 else [sig * (val[0] + self.w * val[1]), sig * (val[0] - self.w * val[1])]
            low_ = ends[0].lower()
            for e in ends[1:]:
                low_ = low_.min(e.lower())
            err = der[0]
            if J:
                err += self.w * der[1]
            for j in range(2, J + 1):
                err += self.w ** j * (up(val[j]) + der[j])
            return (low_ - err).lower(), ends[0]

        n0 = 64
        stack = [(umax * i / n0, umax * (i + 1) / n0) for i in range(n0)]
        best = None
        while stack:
            lo, hi = stack.pop()
            v, centre = piece(lo, hi)
            if v > 0:
                best = v if best is None else best.min(v)
                continue
            require(not (centre < 0), f"tail F_{a}: leading term has the wrong sign near s = {fl(1 / ((lo + hi) / 2)):.3f}")
            require(hi - lo > umax / 2 ** 14, f"tail F_{a}: leading term not certified")
            mid = (lo + hi) / 2
            stack += [(lo, mid), (mid, hi)]
        return best

    def tail(self, a):
        """F_a > 0 for s >= S* off the nodes: F_a = sigma Pi R + Z, Z with double zeros at the nodes"""
        Ba = self.blocks[a]
        Ss = arb(self.Sstar)
        s_lo = self.Sstar - Ba.maxgap
        require(self.nlow < s_lo and s_lo > 0 and s_lo + Ba.maxgap / 2 > self.nlow, "tail cut-offs")
        sig = self.sigma[a]
        J = self.J
        # lower bound of sigma R on [S*, infinity), in the variable u = 1/s on [0, 1/S*]
        Rmin = self._Rlower(a)
        require(Rmin > 0, f"tail F_{a}: sign of the leading term, {Rmin.str(5)}")
        # sup |Z''| on [s_lo, infinity)
        high = [(self.Delta * u).upper() for u in Ba.unit]
        for j in range(J + 1):
            c, d, C = self.coef[j][a]
            fac = self.w ** j if j else arb(1)
            sc = sum((up(c[i]) for i, n in enumerate(Ba.allnodes) if n > self.nlow), arb(0))
            sd = sum((up(d[i]) for i, n in enumerate(Ba.allnodes) if n > self.nlow), arb(0))
            for i, m in enumerate(Ba.masses(sc, sd, arb(0))):
                high[i] = (high[i] + fac * m).upper()
        sl = arb(s_lo)
        Z2 = Ba.pbound(high, 2)
        for b, cab in self.C[a].items():
            Z2 += up(arb(cab)) * self.blocks[b].Kbound(self.var[b], 2, sl)
        Z2 += self.g.sup_second_tail(a, sl)
        margin = Ba.kappa * Rmin - Z2 / 2
        require(margin > 0, f"tail F_{a}: kappa*R = {(Ba.kappa * Rmin).str(5)} vs |Z''|/2 = {(Z2 / 2).str(5)}")
        log(f"tail F_{a}: sigma R >= {Rmin.lower().str(6)}, |Z''| <= {Z2.upper().str(5)}, "
            f"kappa = {Ba.kappa.str(5)}: F >= {margin.lower().str(5)} (s-m)^2 for s >= {fl(self.Sstar)}")
        return margin.lower()
