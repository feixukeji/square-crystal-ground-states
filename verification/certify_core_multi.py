"""Several-parameter version of certify_core.py (the class Block is used unchanged).
Targets and solutions are expanded in parameters (x_1, ..) in the box |x_i| <= width_i; `orders` lists the
multi-indices kept (total degree <= J).  First order terms are minimised at the corners of the box, all higher
orders are bounded in modulus, and the Taylor remainder of the targets is supplied by target.param_rem."""
import itertools
import sys
sys.dont_write_bytecode = True
import certify_core as C
from certify_core import Problem, require, log, fl, PI, fact, up, I
from flint import arb, acb, arb_mat, acb_mat, fmpq, ctx


class Problem2(Problem):
    def __init__(self, blocks, coupling, sigma, target, M, Sstar, nlow, K, orders, widths):
        self.blocks = blocks
        self.names = list(blocks)
        self.C = coupling
        self.sigma = sigma
        self.g = target
        self.M, self.Sstar, self.nlow, self.K = M, C.Q_(Sstar), C.Q_(nlow), K
        self.orders = [tuple(o) for o in orders]
        require(self.orders[0] == (0,) * len(widths), "first order must be zero")
        self.nparam = len(widths)
        self.widths = [arb(C.Q_(w)) for w in widths]
        for w in self.widths:
            require(w > 0, "parameter width")
        self.fac = []
        for o in self.orders:
            f = arb(1)
            for w, j in zip(self.widths, o):
                if j:
                    f *= w ** j
            self.fac.append(f)
        self.first = []                      # positions of the first order terms, one per parameter
        for i in range(self.nparam):
            e = tuple(1 if k == i else 0 for k in range(self.nparam))
            self.first.append(self.orders.index(e))
        self.corners = list(itertools.product((1, -1), repeat=self.nparam))
        self.cross, self.square = [], []
        for pos, o in enumerate(self.orders):
            if sum(o) == 2:
                idx = [i for i, j in enumerate(o) if j]
                (self.square if len(idx) == 1 else self.cross).append((pos, idx))

    def interpolation(self, free, ref, cache=None):
        B, names, O = self.blocks, self.names, self.orders
        require(len(free) == len(O) and len(ref) == len(O), "parameter orders")
        for b in names:
            require(len(B[b].nodes) > 0, "no nodes")
            for j in range(len(O)):
                require(len(ref[j][b]["c"]) == len(B[b].nodes) and len(ref[j][b]["d"]) == len(B[b].nodes),
                        "reference list length")
                require(len(free[j][b]["c"]) == len(B[b].free) and len(free[j][b]["d"]) == len(B[b].free),
                        "free data length")
        cache = {} if cache is None else cache
        if "W" not in cache:
            cache["W"] = {b: B[b].mass_matrix(B[b].allnodes) for b in names}
            log("mass matrices built")
        W = cache["W"]
        coef, mass = [], []
        for j in range(len(O)):
            cj, mj = {}, {}
            for b in names:
                c = [arb(C.Q_(x)) for x in free[j][b]["c"]] + [arb(float.fromhex(x)) for x in ref[j][b]["c"]]
                d = [arb(C.Q_(x)) for x in free[j][b]["d"]] + [arb(float.fromhex(x)) for x in ref[j][b]["d"]]
                Cc = arb(C.Q_(free[j][b]["C"]))
                cj[b] = (c, d, Cc)
                v = acb_mat([[x] for x in c + d + [Cc]])
                r = W[b] * v
                mj[b] = [r[q, 0] for q in range(B[b].NT)]
            coef.append(cj)
            mass.append(mj)
        self.coef, self.mass = coef, mass
        sizes = {b: len(B[b].nodes) for b in names}
        off = {}
        n_un = 0
        for b in names:
            off[b] = n_un
            n_un += 2 * sizes[b]
        ncol_free = sum(2 * len(B[b].free) + 1 for b in names)
        if "sys" not in cache:
            cache["sys"] = self.system(W, sizes, off, n_un, ncol_free)
        Mf, Lm, N = cache["sys"]

        def colsum(a, b, mass_, m0):
            Ba, Bb = B[a], B[b]
            tot = arb(0)
            for r in Ba.R:
                om, ga = Ba.cst[r]
                first = fmpq(int(((arb(m0) - arb(r)) / Ba.P).floor().unique_fmpz()) + 1) * Ba.P + r
                while first <= m0 or not first > 0:
                    first += Ba.P
                g1 = 1 + up(ga)
                for mm, e in zip(mass_, Bb.ent):
                    tot += mm * e[0] * (g1 + PI * e[1]) / om * (-e[2] * arb(first)).exp() / (1 - (-e[2] * Ba.P).exp())
            return (up(arb(self.C[a][b])) * tot).upper()

        S = arb(0)
        delta = arb(0)
        for b in names:
            s_c, s_d, t_c, t_d = arb(0), arb(0), arb(0), arb(0)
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
            c, d, Cc = coef[j][b]
            return sum((up(x) for x in c), arb(0)), sum((up(x) for x in d), arb(0)), up(Cc)

        rT = arb(0)
        rF = arb(0)
        for j in range(len(O)):
            f, x = [], []
            for b in names:
                nf = len(B[b].free)
                c, d, Cc = coef[j][b]
                f += c[:nf] + d[:nf] + [Cc]
                x += c[nf:] + d[nf:]
            jg = [arb(0)] * n_un
            sg = [0] * n_un
            for a in names:
                Ba = B[a]
                for r, n in enumerate(Ba.nodes):
                    om, ga = Ba.node_const(n)
                    t = self.g.taylor(a, n, 1, O[j])
                    jg[off[a] + r] = t[0] / om
                    jg[off[a] + sizes[a] + r] = (t[1] - ga * t[0]) / om
                    sg[off[a] + r] = sg[off[a] + sizes[a] + r] = self.sigma[a]
            res = arb_mat([[-sg[i] * jg[i]] for i in range(n_un)]) \
                - arb_mat(Mf) * arb_mat([[v] for v in f]) - Lm * arb_mat([[v] for v in x])
            rF += self.fac[j] * sum((abs(res[i, 0]) for i in range(n_un)), arb(0))
            kt = arb(0)
            for b in names:
                m_ = B[b].masses(*refmass(j, b))
                for a in names:
                    if b in self.C[a]:
                        kt += colsum(a, b, m_, self.M)
            rT += self.fac[j] * kt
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
        require(Delta < arb("1e-3"), "correction too large")
        self.Delta = Delta
        self.var = {}
        for b in names:
            Bb = B[b]
            tot = [(Delta * u).upper() for u in Bb.unit]
            for j in range(len(O)):
                for i, m_ in enumerate(Bb.masses(*refmass(j, b))):
                    tot[i] = (tot[i] + self.fac[j] * m_).upper()
            self.var[b] = tot
        self._prepare_taylor()

    def system(self, W, sizes, off, n_un, ncol_free):
        """the matrix I + M of the interpolation system (as in certify_core.Problem)"""
        B, names = self.blocks, self.names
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
        N = arb(0)
        for c in range(Linv.ncols()):
            N = N.max(sum((abs(Linv[r, c]) for r in range(Linv.nrows())), arb(0)).upper())
        N = N.upper()
        require(N.is_finite() and N < 10000, "finite block not invertible")
        log("||(finite block)^-1||_1 <=", N.str(8))
        return Mf, Lm, N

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
        self.Dsum = {}
        for j in range(len(self.orders)):
            for b in self.names:
                Bb = self.blocks[b]
                Rq = 2 * max((pc[1] for pc in Bb.pieces), key=fl)
                c, d, Cc = self.coef[j][b]
                ex = [(PI * arb(abs(n)) * arb(Rq)).exp() for n in Bb.allnodes]
                sc = sum((up(c[i]) * ex[i] for i in range(len(ex))), arb(0))
                sd = sum((up(d[i]) * ex[i] for i in range(len(ex))), arb(0))
                self.Dsum[j, b] = [(Bb.dsup[ip][0] * sc + Bb.dsup[ip][1] * sd).upper() for ip in range(len(Bb.pieces))]

    def block_taylor(self, b, c, order_needed=None):
        key = (b, int(c.p), int(c.q))
        if key in self._cache:
            return self._cache[key]
        Bb = self.blocks[b]
        K, n = self.K, len(self.orders)
        ca = arb(c)
        e1 = [(I * PI * t * ca).exp() for t in Bb.T]
        e2 = [(I * PI * z * ca).exp() for z in Bb.z]
        va = acb_mat([[self.mass[j][b][q] * e1[q] for j in range(n)] for q in range(Bb.NT)])
        vb = acb_mat([[self.mass[j][b][q] * e2[q] for j in range(n)] for q in range(Bb.NT)])
        A1 = self.AM[b] * va
        B1 = self.BM[b] * vb
        P = [[None] * (K + 1) for _ in range(n)]
        KP = [[None] * (K + 1) for _ in range(n)]
        qa, qb = [], []
        for ip, (mid, h, i0, jj) in enumerate(Bb.pieces):
            R = 2 * h
            lm, zm, neg = Bb.disc[ip]
            base = 8 * arb(h) * arb(4) ** (-Bb.Nq)
            qa.append((base * (PI * ca * arb(R)).exp(), PI * (arb(mid) + arb(R))))
            qb.append((base * lm * (PI * ca * neg).exp(), PI * zm))
        pa = [q[0] for q in qa]
        pb = [q[0] for q in qb]
        for k in range(K + 1):
            for j in range(n):
                D = self.Dsum[j, b]
                ea = sum((pa[ip] * D[ip] for ip in range(len(D))), arb(0)) / fact(k)
                eb = sum((pb[ip] * D[ip] for ip in range(len(D))), arb(0)) / fact(k)
                if j == 0:
                    ea += Bb.pbound(Bb.unit, k) * self.Delta / fact(k)
                    eb += Bb.Kbound(Bb.unit, k, ca.max(arb(0))) * self.Delta / fact(k)
                P[j][k] = A1[k, j].real + arb(0, ea.upper())
                KP[j][k] = B1[k, j].real + arb(0, eb.upper())
            pa = [pa[ip] * qa[ip][1] for ip in range(len(qa))]
            pb = [pb[ip] * qb[ip][1] for ip in range(len(qb))]
        self._cache[key] = (P, KP)
        return P, KP

    def H_taylor(self, a, c):
        K, n = self.K, len(self.orders)
        P, _ = self.block_taylor(a, c)
        kp = {b: self.block_taylor(b, c)[1] for b in self.C[a]}
        out = []
        for j in range(n):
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
        for j in range(len(self.orders)):
            g = self.g.taylor(a, c, self.K, self.orders[j])
            out.append([h + x for h, x in zip(H[j], g)])
        return out

    def _endpoints(self, f, k):
        """values at the corners of the box of f_0 + sum x_i f_i + sum_{i<j} x_i x_j f_ij (multilinear, so its
        minimum over the box is attained at a corner); the pure squares are treated separately"""
        out = []
        for signs in self.corners:
            v = f[0][k]
            for s, w, pos in zip(signs, self.widths, self.first):
                v += s * w * f[pos][k]
            for pos, (i, j) in self.cross:
                v += signs[i] * signs[j] * self.fac[pos] * f[pos][k]
            out.append(v)
        return out

    def _square_penalty(self, values):
        """lower bound of sum x_i^2 v_i over the box, v_i lower bounds: values[pos] -> arb"""
        s = arb(0)
        for pos, idx in self.square:
            v = values(pos).lower()
            if v < 0:
                s += self.fac[pos] * v
        return s

    def _modulus_part(self, f, r, kmin, second):
        """sum of the terms bounded in modulus: order zero with k >= kmin, first order with k >= kmin,
        higher orders all k (>= 2 if second derivative)"""
        K = self.K
        pw = [arb(1)]
        for k in range(K + 1):
            pw.append(pw[-1] * r)
        s = arb(0)
        for j, o in enumerate(self.orders):
            total = sum(o)
            t = arb(0)
            for k in range(2 if second else 0, K + 1):
                if total >= 3 or k >= kmin:
                    t += (k * (k - 1) * pw[k - 2] if second else pw[k]) * up(f[j][k])
            s += self.fac[j] * t
        return s

    def lower_value(self, a, c, rho, target=True):
        """lower bound of F_a (or of H_a if target=False) on [c-rho, c+rho] for all parameters in the box"""
        f = self.F_taylor(a, c) if target else self.H_taylor(a, c)
        r = arb(rho)
        K = self.K
        low = None
        for f0, f1, f2 in zip(*(self._endpoints(f, k) for k in (0, 1, 2))):
            if f2 > 0:
                if abs(f1) < 2 * f2 * r:
                    v = f0 - f1 * f1 / (4 * f2)
                elif abs(f1) >= 2 * f2 * r:
                    v = f0 - abs(f1) * r + f2 * r * r
                else:
                    v = f0 - abs(f1) * r
            elif f2 < 0:
                v = f0 - abs(f1) * r + f2 * r * r
            else:
                v = f0 - abs(f1) * r - abs(f2) * r * r
            low = v.lower() if low is None else low.min(v.lower())
        low += self._square_penalty(lambda p: f[p][0] - abs(f[p][1]) * r - abs(f[p][2]) * r * r)
        s = self._modulus_part(f, r, 3, False)
        if target:
            rem = self.remainder(a, c, rho, K + 1) * r ** (K + 1) / fact(K + 1)
            pr = self.g.param_rem(a, c, r, 0)
        else:
            lo = (arb(c) - r).max(arb(0))
            rem = self.deriv_sup(a, K + 1, lo) * r ** (K + 1) / fact(K + 1)
            pr = arb(0)
        return (low - s - rem - pr).lower(), f[0][0]

    def lower_second(self, a, c, rho):
        f = self.F_taylor(a, c)
        r = arb(rho)
        K = self.K
        low = None
        for f2, f3 in zip(*(self._endpoints(f, k) for k in (2, 3))):
            v = (2 * f2 - 6 * abs(f3) * r).lower()
            low = v if low is None else low.min(v)
        low += self._square_penalty(lambda p: 2 * f[p][2] - 6 * abs(f[p][3]) * r)
        s = self._modulus_part(f, r, 4, True)
        rem = self.remainder(a, c, rho, K + 1) * r ** (K - 1) / fact(K - 1)
        pr = self.g.param_rem(a, c, r, 2)
        return (low - s - rem - pr).lower()

    def remainder(self, a, c, rho, m):
        lo = arb(c) - arb(rho)
        lo = lo.max(arb(0))
        return (self.deriv_sup(a, m, lo) + self.g.deriv_sup(a, c, rho, m, self.orders, self.fac)).upper()

    def _Rlower(self, a):
        Ba = self.blocks[a]
        n = len(self.orders)
        sig = self.sigma[a]
        low = [i for i, nd in enumerate(Ba.allnodes) if nd <= self.nlow]
        nodes = [arb(Ba.allnodes[i]) for i in low]
        data = []
        for j in range(n):
            c, d, Cc = self.coef[j][a]
            data.append(([c[i] for i in low], [d[i] for i in low], Cc))
        umax = fmpq(1) / self.Sstar

        def piece(lo, hi):
            u0, h = (lo + hi) / 2, (hi - lo) / 2
            x = arb(u0)
            box = arb(u0, h)
            inv0 = [1 / (1 - nd * x) for nd in nodes]
            inv1 = [1 / (1 - nd * box) for nd in nodes]
            val, der = [], []
            for c, d, Cc in data:
                v = Cc
                for ci, di, q in zip(c, d, inv0):
                    z = x * q
                    v += ci * z * z + di * z
                dv = arb(0)
                for ci, di, q in zip(c, d, inv1):
                    dv += 2 * ci * box * q ** 3 + di * q * q
                val.append(v)
                der.append(up(dv) * arb(h))
            ends = [sig * e for e in self._endpoints([[v] for v in val], 0)]
            low_ = ends[0].lower()
            for e in ends[1:]:
                low_ = low_.min(e.lower())
            low_ += self._square_penalty(lambda p: sig * val[p])
            err = der[0]
            for j, o in enumerate(self.orders):
                if 1 <= sum(o) <= 2:
                    err += self.fac[j] * der[j]
                elif sum(o) >= 3:
                    err += self.fac[j] * (up(val[j]) + der[j])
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
            require(not (centre < 0), f"tail F_{a}: leading term has the wrong sign")
            require(hi - lo > umax / 2 ** 14, f"tail F_{a}: leading term not certified")
            mid = (lo + hi) / 2
            stack += [(lo, mid), (mid, hi)]
        return best

    def tail(self, a):
        Ba = self.blocks[a]
        s_lo = self.Sstar - Ba.maxgap
        require(self.nlow < s_lo and s_lo > 0 and s_lo + Ba.maxgap / 2 > self.nlow, "tail cut-offs")
        Rmin = self._Rlower(a)
        require(Rmin > 0, f"tail F_{a}: sign of the leading term, {Rmin.str(5)}")
        high = [(self.Delta * u).upper() for u in Ba.unit]
        for j in range(len(self.orders)):
            c, d, Cc = self.coef[j][a]
            sc = sum((up(c[i]) for i, n in enumerate(Ba.allnodes) if n > self.nlow), arb(0))
            sd = sum((up(d[i]) for i, n in enumerate(Ba.allnodes) if n > self.nlow), arb(0))
            for i, m_ in enumerate(Ba.masses(sc, sd, arb(0))):
                high[i] = (high[i] + self.fac[j] * m_).upper()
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

    # ------------------------------------------------------------------ node cells
    def lower_node(self, a, n, rho):
        """lower bound of F_a(s)/(s-n)^2 on [n-rho, n+rho] for all parameters in the box.  Uses that the exact
        solution has F_a(n) = F_a'(n) = 0, so F_a(n+h)/h^2 = sum_{k>=2} f_k h^{k-2} + remainders."""
        f = self.F_taylor(a, n)
        r = arb(rho)
        K = self.K
        low = None
        for f0, f1, f2 in zip(*(self._endpoints(f, k) for k in (2, 3, 4))):
            if f2 > 0:
                if abs(f1) < 2 * f2 * r:
                    v = f0 - f1 * f1 / (4 * f2)
                elif abs(f1) >= 2 * f2 * r:
                    v = f0 - abs(f1) * r + f2 * r * r
                else:
                    v = f0 - abs(f1) * r
            elif f2 < 0:
                v = f0 - abs(f1) * r + f2 * r * r
            else:
                v = f0 - abs(f1) * r - abs(f2) * r * r
            low = v.lower() if low is None else low.min(v.lower())
        low += self._square_penalty(lambda p: f[p][2] - abs(f[p][3]) * r - abs(f[p][4]) * r * r)
        pw = [arb(1)]
        for k in range(K + 1):
            pw.append(pw[-1] * r)
        s = arb(0)
        for j, o in enumerate(self.orders):
            total = sum(o)
            t = arb(0)
            for k in range(2, K + 1):
                if total >= 3 or k >= 5:
                    t += pw[k - 2] * up(f[j][k])
            s += self.fac[j] * t
        rem = self.remainder(a, n, rho, K + 1) * r ** (K - 1) / fact(K + 1)
        pr = self.g.param_rem(a, n, r, 2) / 2
        return (low - s - rem - pr).lower()

    def positivity(self, a, lo_start, stats):
        Ba = self.blocks[a]
        Sstar = self.Sstar
        nodes = [n for n in Ba.nodes if n - fmpq(1, 4) < Sstar]
        require(fmpq(self.M) > Sstar + Ba.maxgap, "M too small for the compact range")
        prev = C.Q_(lo_start)
        for n in nodes:
            rho = fmpq(1, 4)
            while True:
                lb = self.lower_node(a, n, rho)
                if lb > 0:
                    break
                require(rho > fmpq(1, 64), f"F_{a}: not certified near node {fl(n)} ({lb.str(5)})")
                rho = rho / 2
            stats["nodes"] += 1
            if stats["minnode"] is None or lb < stats["minnode"][0]:
                stats["minnode"] = (lb, fl(n))
            if n - rho > prev:
                self.regular(a, prev, n - rho, stats)
            prev = n + rho
        if prev < Sstar:
            self.regular(a, prev, Sstar, stats)
