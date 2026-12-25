"""Shared helper: build the interpolation problem of one endpoint of an LLL certificate."""
import os
import certify_core as C
import verify_lll as VA
from flint import fmpq

CERT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates")


def problem_lll(cert, ep, nq=72):
    alpha = C.Q_(ep["alpha"])
    theta = C.Q_(cert["theta"])
    M = int(cert["M"])
    blocks = {}
    for name in ("e", "o", "h"):
        d = cert["blocks"][name]
        blocks[name] = C.Block(name, d["P"], d["R"], d["free_nodes"], theta, theta, M, nq, fmpq(1, 8))
    VA.check_covering(blocks)
    half = fmpq(1, 2)
    coupling = {"e": {"h": fmpq(-1), "e": half, "o": half},
                "o": {"h": fmpq(1), "e": half, "o": half},
                "h": {"e": half, "o": -half}}
    sigma = {"e": -1, "o": -1, "h": 1}
    target = VA.TargetA(alpha, theta)
    pr = C.Problem(blocks, coupling, sigma, target, M, "60", "40", K=20)
    pr.interpolation([ep["free"]], [ep["coeffs"]])
    return pr, alpha, theta
