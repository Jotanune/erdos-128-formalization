"""Check the exact arithmetic and scope of the B09 campaign proposal."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

from nexus.inputs import campaign_from_record
from nexus.leverage import Gate

from ..b08.audit_certificate import (
    poly_add as add,
    poly_mul as mul,
    poly_scale as scale,
    positive_ray_transform,
    shifted_at,
)


HERE = Path(__file__).resolve().parent
BRANCH = "b09-dense-core-joint-cut-density-budget"
FAMILY = "bcl-minimum-cut-upper-root-joint-moments"
PARADIGM = "bcl-same-cut-joint-cut-density-budget"
KEY = "b64c91d35bd2a93ce4cf31a9bd2cec440d6f322e455ea044dac4e5ed5cdabb2e"
HYPOTHESES = ("finite-simple-triangle-free-graph", "normalized-nonnegative-capacities", "same-optimal-cut")
LEFT, RIGHT = F(3, 8), F(4339, 10000)
I_FLOOR, I, ALPHA = F(411, 10000), F(2, 47), F(919, 2500)
P0, P1, PENALTY = F(151, 1000), F(3197, 20000), F(3, 20)
T, REGIONAL = F(489, 20000), F(488899, 20000000)
ETA, EPS = F(1, 100), F(13, 100000)
PIECES = 8
BUDGET = "i + (3/20)(P - 151/1000)"
ANTECEDENT = (
    "For every finite simple triangle-free graph with normalized nonnegative real capacities, "
    "if the minimum interior cut energy i > 411/10000, every minimum cut has smaller-side "
    "mass 3/8 < x < 4339/10000, and P = E(w) > 151/1000"
)
CLAIM = f"{ANTECEDENT}, then {BUDGET} <= 2/47 implies beta < 489/20000."
BRIDGE = (
    f"Partition the attached B08 dense core by {BUDGET} <= 2/47 and {BUDGET} > 2/47. "
    "The first branch uses a common quota tangent and a common restitution tangent on each of "
    "eight mass intervals, then checks the endpoints of the BCL density range. The strict "
    "complement retains the same graph, i > 411/10000, every minimum cut in "
    "3/8 < x < 4339/10000, P > 151/1000, and target 489/20000."
)


def archived_name(target):
    return f"joint_budget_{target.numerator}_{target.denominator}_{P1.numerator}_{P1.denominator}_{PIECES}.json"


def proposal_record():
    sources = (
        "joint_cut_density_contract.md", "strategy_strategist.md", "joint_cut_density_budget.py",
        "joint_budget_certificate.py", archived_name(T), archived_name(REGIONAL),
        "../b08/audit.md", "../b08/audit_certificate.py",
    )
    return {
        "branch": BRANCH, "paradigm": PARADIGM, "scope": "universal", "purpose": "reduction",
        "version": 1, "phase": "open", "claim": CLAIM, "bridge": BRIDGE,
        "domain": "erdos128-bound", "family": FAMILY, "hypotheses": list(HYPOTHESES),
        "obligation_key": KEY, "analytic_channel": "independent",
        "parameters": {
            "edge_count": "unordered-once", "mass_quota": "1/2", "target": str(T),
            "strict_cut_floor": str(I_FLOOR), "strict_mass_band": [str(LEFT), str(RIGHT)],
            "strict_density_floor": str(P0), "density_upper_enclosure": str(P1),
            "cut_budget": f"{BUDGET} <= 2/47", "cut_budget_complement": f"{BUDGET} > 2/47",
            "uniform_regional_comparator": str(REGIONAL), "x_intervals": PIECES,
            "dependencies": ["BCL 1.2(a,b)", "B08 M1-M3 and centered restitution"],
            "source": "cycles/b09/strategy_strategist.md",
            "evidence_sha256": {name: sha256((HERE / name).read_bytes()).hexdigest() for name in sources},
        },
    }


def check_cell(a, b, target, contact, tangent):
    x, y, k = (F(0), F(1)), (F(1), F(-1)), (F(1, 2), F(-1))
    xy, xk, yk, yy = mul(x, y), mul(x, k), mul(y, k), mul(y, y)
    xxk = mul(x, xk)
    low_top, low_slope = shifted_at(target, a, F(0))
    eps = F(0) if low_top < 0 < low_slope else EPS
    m = add((target,), scale(yk, -eps))
    ym = mul(y, m)
    j_cap = add((I-target,), scale(xk, F(1, 2)))

    def enclose(num, den):
        return positive_ray_transform(num, den, a, b)

    r_hi = enclose(scale(j_cap, 2), yy)[1]
    s_hi = enclose(add(j_cap, (-target,)), yk)[1]
    degree_lo = enclose(add(scale(m, 2), scale(xk, -1)), xy)[0]
    d_lo = 4*degree_lo - max(F(0), s_hi-4*target/(1-a))
    g2 = 4+4*target
    g_slope = d_lo+2*g2*contact
    assert contact >= 0 and contact*(d_lo+g2*contact) >= 0 and g_slope > 0
    assert r_hi > 0 and 0 <= tangent < s_hi
    change_hi = enclose(x, mul(y, yk))[1]
    assert change_hi > 0
    gamma_lo = enclose(add(ym, scale(xk, -ALPHA/2)), mul(x, yy))[0]
    q_lo, b_lo = (F(1, 2)-b)/(1-b), target/(1-a)**2
    slope = q_lo+b_lo*s_hi/(s_hi-tangent)**2
    intercept = -b_lo*tangent**2/(s_hi-tangent)**2
    assert slope > 0

    slopes, demands, gaps = [], [], []
    for density in (P0, P1):
        cut_cap = I-PENALTY*(density-P0)
        price_num = add(add(scale(xk, 2*(density-cut_cap-target)), scale(xy, 2*(cut_cap-target))),
                        scale(ym, -1))
        price_hi = max(F(0), enclose(price_num, xxk)[1])
        level = add(xxk, scale(add(scale(x, target-cut_cap), ym), -2))
        j_hi = enclose(mul(m, level), mul(xy, xxk))[1]
        j_slope = enclose(add(level, scale(ym, -2)), mul(xxk, yy))[1]
        slopes.append(j_slope+price_hi*r_hi*change_hi/g_slope)

        cost_num = mul(x, add((cut_cap,), scale(k, 2*density)))
        demand = enclose(add(scale(y, 2*target), scale(cost_num, -1)), scale(mul(yk, k), 2))[0]
        demands.append(demand)
        gaps.append(slope*min(gamma_lo, demand)+intercept-j_hi-price_hi*contact)
    assert max(slopes) < 0 and min(gaps) > 0
    return {
        "x": [str(a), str(b)], "epsilon": str(eps), "g_slope": str(g_slope),
        "price_slopes": list(map(str, slopes)), "endpoint_demands": list(map(str, demands)),
        "endpoint_gaps": list(map(str, gaps)), "gap": str(min(gaps)),
    }


def replay(target, minimum_gap):
    psi = F(3, 2)*ALPHA**2-F(5, 4)*ALPHA+F(9, 32)
    assert F(1, 3) < ALPHA < LEFT and psi < target and F(3, 128) < target < F(1, 32)
    low_top, low_slope = shifted_at(target, LEFT, ETA)
    assert low_top < 0 < low_slope and 2/(1+4*target)-8 < 0
    assert 0 < EPS < ETA and (ETA-EPS)**2/4 < 8*target*EPS
    report = json.loads((HERE / archived_name(target)).read_bytes())
    assert report["analytic_channel"] == "empirical_probe" and F(report["target"]) == target
    assert tuple(map(F, report["P"])) == (P0, P1) and report["count"] == PIECES
    proposal, = [row for row in report["results"] if F(row["penalty"]) == PENALTY]
    ends = [LEFT+(RIGHT-LEFT)*F(index, PIECES) for index in range(PIECES+1)]
    result = []
    for a, b, row in zip(ends[:-1], ends[1:], proposal["cells"], strict=True):
        assert row["state"] == "closed" and tuple(map(F, row["x"])) == (a, b)
        checked = check_cell(a, b, target, F(row["n0"]), F(row["tangent"]))
        assert all(checked[name] == row[name] for name in ("gap", "endpoint_gaps", "endpoint_demands"))
        result.append(checked)
    assert len(result) == PIECES
    gap = min(F(row["gap"]) for row in result)
    assert gap > minimum_gap
    return {"target": str(target), "minimum_gap": str(gap), "cells": result}


def evidence():
    assert LEFT < RIGHT < F(1, 2) and F(1, 25) < I_FLOOR < I
    assert P0 < P1 and PENALTY > 0 and I_FLOOR < I-PENALTY*(P1-P0)
    assert REGIONAL < T
    return {"base": replay(T, F(69, 100000)), "regional": replay(REGIONAL, F(25, 100000))}


def check_campaign(proposal):
    try:
        if proposal != campaign_from_record(proposal_record()):
            return Gate(False, "The proposal must match the attached B08 core and the exact budget dichotomy.",
                        code="b09_joint_budget_scope_mismatch")
        evidence()
    except (OSError, ValueError, AssertionError, ArithmeticError, KeyError, TypeError) as error:
        return Gate(False, f"The rational B09 enclosure did not reproduce: {error}",
                    code="b09_joint_budget_unverified")
    return Gate(True, "The rational endpoint comparisons reproduce the scoped joint-budget reduction. "
                "The strict complementary branch remains open at 489/20000.", code="b09_joint_budget_verified")
