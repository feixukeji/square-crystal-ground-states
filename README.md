# The staggered square lattice as a ground state of two-component systems

Xulei Sun

**Two problems.** (A) The two-component lowest Landau level energy of rapidly rotating binary Bose-Einstein condensates, E = average of |u1|^4 + |u2|^4 + 2 alpha |u1 u2|^2. (B) The ground state of a classical bilayer Wigner crystal: point charges on two planes at distance d, with neutralising backgrounds (density one per layer).

**Results.** In both problems two square lattices shifted by half a period have the lowest energy per unit area among all periodic configurations, with arbitrary period lattice, and no other configuration attains this energy:

- Theorem A: for alpha in [0.495, 0.846], including unequal average densities of the two components, attainment and the thermodynamic limit;
- Theorem B: for d in [0.366, 0.5], including unequal particle numbers of the two layers and the thermodynamic limit;
- Theorem C: every state of almost minimal energy is locally close to such a pair of square lattices at most places;
- Theorem D: leading-order energy and local structure of two-component condensates in a harmonic trap with fast rotation.

The paper also treats unequal intra-component couplings, small polarisation, screened (Yukawa) bilayers and the leading order of the many-body ground state energy.

The paper is [paper/main.pdf](paper/main.pdf) (source [paper/main.tex](paper/main.tex)). The proofs use inequalities verified with interval arithmetic, and Theorems A and B (the latter for d in [0.37, 0.495]) are also formalised in Lean 4. Table 1 of the paper records which statement rests on what.

## Layout

| Path | Contents |
| --- | --- |
| `paper/` | `main.tex`, `main.pdf` |
| `verification/` | interval arithmetic programs, certificates, reference output |
| `lean/` | Lean 4.34.1 / Mathlib project for Theorems A and B |

## Interval arithmetic verification

Requirements: Linux, Python 3.11 or later, `python-flint` 0.9.0 (ball arithmetic of FLINT/Arb). No other packages.

```sh
pip install python-flint==0.9.0
cd verification
JOBS=4 ./run_all.sh            # output in verification/output/
```

`run_all.sh` runs 20 certifications and 23 computations of rigorous constants. Each uses one core. A certification succeeds only if its log ends with `ALL CHECKS PASSED`; the script exits with status 0 only if all 43 tasks succeed. A single task can be run by itself, for example

```sh
python verify_lll.py certificates/lll_alpha_0495.json
python verify_bilayer.py certificates/bilayer_d_0370_0485.json --interval 0
```

**Reference run** (`reference_output/`: one log per task, `summary.txt`, and `times.txt` with wall time in seconds and peak resident memory): Python 3.11.11, python-flint 0.9.0, Intel Xeon Platinum 8562Y+. All 43 tasks succeeded in 16 minutes with `JOBS=4`; the sum over all tasks is 63 minutes. No task used more than 0.6 GB of memory.

| Group | Tasks | Total time | Largest single task |
| --- | --- | --- | --- |
| `verify_lll.py` | 4 | 0.5 min | 10 s |
| `verify_bilayer.py` | 4 | 19 min | 10 min (`bilayer_d_0370_0485`) |
| `verify_coupling.py` | 2 | 0.7 min | 22 s |
| `verify_screened.py` | 10 | 38 min | 5 min |
| constants | 23 | 5 min | 20 s |

### Programs and certificates

| Program | Certificates | Statement in the paper |
| --- | --- | --- |
| `verify_lll.py` | `lll_alpha_0495`, `lll_alpha_0846`, `lll_alpha_0500_0800` | Proposition 3.6 (Theorem A) |
| `verify_lll.py` | `lll_alpha_0497_0845` | used for the second range of Theorem 9.1 |
| `verify_bilayer.py` | `bilayer_d_0366_0370`, `..._0370_0485`, `..._0485_0495`, `..._0495_0500` | Proposition 3.7 (Theorem B) |
| `verify_coupling.py ... 1` | `coupling_alpha_0500_0800` | Theorem 9.1, first range |
| `verify_coupling.py ... 3/10` | `coupling_alpha_0497_0845` | Theorem 9.1, second range |
| `verify_screened.py` | `screened_box01` to `screened_box10` | Theorem 9.4 |
| `constants_lll.py` | `lll_*` | the values of lambda_+(0) and estimate (8.2) |
| `constants_bilayer.py`, `constants_screened.py` | `bilayer_*`, `screened_*` | lower bounds for mu_-(0) |

The screened boxes (distance d, beta = kappa^2/(4 pi^2), kappa the inverse screening length):

| box | d | beta | box | d | beta |
| --- | --- | --- | --- | --- | --- |
| 01 | [0.40, 0.42] | [0, 0.102] | 06 | [0.455, 0.49] | [0, 0.102] |
| 02 | [0.40, 0.42] | [0.102, 0.229] | 07 | [0.455, 0.49] | [0.102, 0.229] |
| 03 | [0.42, 0.455] | [0, 0.102] | 08 | [0.455, 0.49] | [0.229, 0.406] |
| 04 | [0.42, 0.455] | [0.102, 0.229] | 09 | [0.455, 0.49] | [0.406, 0.52] |
| 05 | [0.42, 0.455] | [0.229, 0.406] | 10 | [0.455, 0.49] | [0.52, 0.634] |

`certify_core.py` contains the generic part (spectral data, quadrature, the interpolation system, sign conditions); `certify_core_multi.py` is its version with several parameters. A certificate holds the dampings, the truncation, the node classes, the prescribed data and reference values of the unknowns; nothing in it is trusted. (The field `lp_margin` is a floating point diagnostic of the program which produced the data; it is not read.)

## Lean formalisation

See [lean/README.md](lean/README.md).

## Changes in version 2

- Section 7: the ambiguity function of a tempered state and the product used in Lemma 7.2 are defined explicitly as distributions, with the continuity needed for the approximation by Schwartz functions; the crystallisation argument for non-periodic limits of bilayer configurations is a separate statement (Lemma 7.6); the remark on the zeros in the good region is made precise.
- Section 8: the compactness step in the proof of Theorem D (iii) is written out.
- Section 9: Theorem 9.3 states in which sense the two densities of almost minimisers are in a fixed ratio; the proofs of Theorems 9.4 and 9.5 give more detail on the limit of zero screening and on the rate for square tori.

The other theorems, the certificates and the Lean statements are unchanged.

## Licence

Paper: CC BY 4.0. Code and certificates: Apache 2.0. See [LICENSE-paper.md](LICENSE-paper.md) and [LICENSE](LICENSE).
