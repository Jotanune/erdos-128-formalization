"""Replay the audited B09 implication and check the exact discovery signed by it."""

from dataclasses import replace
from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from nexus.dominance import Affine, Bound, Domain, diff_dominance_check
from nexus.formats import identity
from nexus.leverage import Scope
from nexus.semantic import LedgerScope, SemanticClaim

from ..b08.audit_certificate import poly_add as add, poly_mul as mul, poly_scale as scale


HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
BRIEF = "373a0efdc344e9a5cf3a4c5e5455240ab745b84a336aff9639e27839e3b05b78"
KEY = "b64c91d35bd2a93ce4cf31a9bd2cec440d6f322e455ea044dac4e5ed5cdabb2e"
BRANCH = "b09-dense-core-joint-cut-density-budget"
TOPIC = "weighted-half-energy-in-b09-dense-core-joint-budget"
LEFT, RIGHT = F(3, 8), F(4339, 10000)
FLOOR, I, ALPHA = F(411, 10000), F(2, 47), F(919, 2500)
P0, P1, PENALTY = F(151, 1000), F(3197, 20000), F(3, 20)
BASE, TARGET, REGIONAL, B08 = F(49, 2000), F(489, 20000), F(488899, 20000000), F(48899, 2000000)
ETA, EPS = F(1, 100), F(13, 100000)
EXTERNAL = ("Balogh–Clemen–Lidický, Max Cuts in Triangle-free Graphs, arXiv:2103.14179v1, Theorem 1.2(a,b)",)
BASE_HYPOTHESES = frozenset(("finite-simple-triangle-free-graph", "normalized-nonnegative-capacities",
                            "same-optimal-cut"))
DENSE = BASE_HYPOTHESES | {
    "all-minimum-cut-smaller-masses-in-(3/8,4339/10000)", "i>411/10000", "P=E(w)>151/1000",
}
BUDGET = "i + (3/20)(P - 151/1000)"
HYPOTHESES = DENSE | {f"{BUDGET} <= 2/47"}
COMPLEMENT = f"{BUDGET} > 2/47 at beta < 489/20000 in the same B08 dense core"
EVIDENCE = {
    "kind": "b09-audited-dense-core-joint-budget-ceiling",
    "audit": "cycles/b09/audit.md",
    "audit_sha256": "d2fdba84764ccd3710bbc7d7631e0a840edad48c1516076967fcd8db0a130869",
    "arithmetic": "cycles/b09/audit_certificate.py",
    "external": list(EXTERNAL),
    "campaign_target": str(TARGET),
    "discovery_target": str(REGIONAL),
    "conclusion": "beta < 488899/20000000",
    "normalization": "physical mass 1/2; unordered edges once; oriented density rho=2P",
    "budget_complement": COMPLEMENT,
    "global_coverage": 0,
}
PINS = {
    "brief_auditor.json": "f74d864791ceee941735f935c76d7ddb0e19b26f6ce4f770cbc2d66e42c801fc",
    "gate_strategist.json": "89b24a6c84861c80c2996550513fcfb556b863d41b714d8f79c252aecf6e56d8",
    "handoff_adversary.json": "d514ae2878448685056d1f0a7b22d03d24f7c877c40ccf40abe45572edfe366e",
    "checks_adversary.json": "b252a1f53ade429523f9cf4f40357e803dbd3d68ac79a2c18efd74850f151719",
    "stress_adversary.json": "d42742325bc22d918552cde1661be03771bfb9bda8b4ac2659ad2158ec9baa98",
    "coverage_start.json": "da9f4ad41c7039ab12e6a8a65a6acc9daa521602a550d574d0537ea74a51dddf",
    "../b08/obligation_dense_core.json": "c1e9de4b7f4903d69d630d9d8bcc66dabd23b6fb0a244b83f7b4fbac272200df",
    "../b08/tree_end.json": "b575d28432a91247fc1baf74b3540a4ce804fcf1e7cbc7568c24a6c1763a0b97",
    "../b08/discovery_auditor.json": "ebc1d88c8d23439499610d1132e52fbffc574c4683a6f3ed54c25b8ed69a4286",
    "../b03/discovery_auditor.json": "2a98217a44ff9c990eddded9beaba3009970bae2df7141502036e06d8fbcebbd",
}


def upper(name, threshold, hypotheses):
    return Bound(name, TOPIC, "upper", "min", (Affine(threshold, (0, 0, 0)),), hypotheses)


def predecessors():
    return (
        upper("b09-universal-accepted-bound", BASE, BASE_HYPOTHESES),
        upper("b09-composition-reference", TARGET, HYPOTHESES),
        upper("b08-tighter-uniform-central-density-tail", B08,
              (DENSE - {"P=E(w)>151/1000"}) | {"P=E(w)<=151/1000"}),
        upper("b03-full-low-cut-guard", TARGET, BASE_HYPOTHESES | {"i<=411/10000"}),
    )


def proposal():
    return (
        upper("b09-tighter-dense-core-joint-budget", REGIONAL, HYPOTHESES),
        SemanticClaim(Scope.RESTRICTED, LedgerScope.EXTERNAL, 1, tuple(sorted(HYPOTHESES)), EXTERNAL),
        Domain(("x", "i", "P"), ((LEFT, RIGHT), (FLOOR, I), (P0, P1)),
               constraints=(Affine(0, (0, -1, 1)), Affine(I+PENALTY*P0, (0, -1, -PENALTY))),
               strict=(Affine(-LEFT, (1, 0, 0)), Affine(RIGHT, (-1, 0, 0)),
                       Affine(-FLOOR, (0, 1, 0)), Affine(-P0, (0, 0, 1)))),
    )


def pinned(path, digest):
    raw = (HERE / path).read_bytes()
    assert sha256(raw).hexdigest() == digest, path
    return json.loads(raw) if path.endswith(".json") else None


def check_sources():
    sources = {name: pinned(name, digest) for name, digest in PINS.items()}
    pinned("audit.md", EVIDENCE["audit_sha256"])
    brief = sources["brief_auditor.json"].copy()
    assert brief.pop("brief_sha256") == identity(brief) == BRIEF
    assert brief["role"] == "auditor" and brief["obligation_key"] == KEY
    active = brief["context"]["active_candidate"]
    gate, handoff = sources["gate_strategist.json"], sources["handoff_adversary.json"]
    campaign = gate["campaign"]
    assert active["branch"] == campaign["branch"] == BRANCH and active["version"] == campaign["version"] == 1
    assert active["obligation_key"] == campaign["obligation_key"] == handoff["obligation_key"] == KEY
    assert active["receipt_ref"] == gate["event_ref"] == handoff["output_ref"]
    assert active["promotable"] and active["analytic_channel"] == "independent" and handoff["outcome"] == "survived"
    assert gate["decision"]["code"] == "deduction_verified" and gate["evaluation_count"] == 0
    assert campaign["purpose"] == "reduction" and campaign["scope"] == active["scope"] == "universal"
    assert frozenset(campaign["hypotheses"]) == frozenset(active["hypotheses"]) == BASE_HYPOTHESES
    params = campaign["parameters"]
    assert params["edge_count"] == "unordered-once" and F(params["mass_quota"]) == F(1, 2)
    assert F(params["target"]) == TARGET and F(params["uniform_regional_comparator"]) == REGIONAL
    assert F(params["strict_cut_floor"]) == FLOOR and tuple(map(F, params["strict_mass_band"])) == (LEFT, RIGHT)
    assert F(params["strict_density_floor"]) == P0 and F(params["density_upper_enclosure"]) == P1
    assert params["cut_budget"] == f"{BUDGET} <= 2/47" and params["cut_budget_complement"] == f"{BUDGET} > 2/47"
    assert params["x_intervals"] == 8 and params["dependencies"][0] == "BCL 1.2(a,b)"
    pins = params["evidence_sha256"]
    assert sources["checks_adversary.json"]["pins"] == pins
    sources.update({name: pinned(name, digest) for name, digest in pins.items()})
    assert sources["stress_adversary.json"]["physical_two_block_checks"] == 36
    assert sources["stress_adversary.json"]["profiles_proven_outside_core"] == 36
    core, tree = sources["../b08/obligation_dense_core.json"], sources["../b08/tree_end.json"]
    node = next(node for node in tree["nodes"] if node["key"] == KEY)
    assert node["status"] == "open" and KEY in tree["open_frontier"]
    for field in ("statement", "instance", "hypotheses", "representation", "quantifier", "parent_goal"):
        assert core[field] == node[field]
    assert node["quantifier"] == "forall"
    assert node["representation"] == "real weighted physical half of mass 1/2, each unordered edge counted once"
    assert "every minimum cut" in node["statement"] and "P=E(w) > 151/1000" in node["statement"]
    return sources


def bernstein_bounds(numerator, denominator, a, b):
    degree = max(len(numerator), len(denominator))-1

    def coefficients(poly):
        # Substitute x=a+(b-a)t, then expand each t**k in Bernstein basis.
        powers = [sum(poly[j]*comb(j, k)*a**(j-k)*(b-a)**k for j in range(k, len(poly)))
                  for k in range(degree+1)]
        return [sum(powers[k]*F(comb(index, k), comb(degree, k)) for k in range(index+1))
                for index in range(degree+1)]

    divisor = coefficients(denominator)
    assert min(divisor) > 0
    quotients = [p/q for p, q in zip(coefficients(numerator), divisor, strict=True)]
    return min(quotients), max(quotients)


def degree_quadratic(target, a, shift):
    mu = target/(a*(1-a))
    linear = 8*target + 2*mu + shift
    top = mu-4*target-2*mu*(2*mu+shift)+linear**2/(4*(1+4*target))
    derivative = 1-8*mu-2*shift+linear/(1+4*target)
    return top, derivative


def check_cell(a, b, target, n0, f0):
    x, y, k = (F(0), F(1)), (F(1), F(-1)), (F(1, 2), F(-1))
    xy, xk, yk, yy = mul(x, y), mul(x, k), mul(y, k), mul(y, y)
    xxk = mul(x, xk)

    def bounds(numerator, denominator):
        return bernstein_bounds(numerator, denominator, a, b)

    value, derivative = degree_quadratic(target, a, F(0))
    eps = F(0) if value < 0 < derivative else EPS
    # j_* = y*m/x, mu_* = m/(xy), and cap_j is an upper bound on j.
    m = add((target,), scale(yk, -eps))
    ym = mul(y, m)
    cap_j = add((I-target,), scale(xk, F(1, 2)))
    r_hi = bounds(scale(cap_j, 2), yy)[1]
    s_hi = bounds(add(cap_j, (-target,)), yk)[1]
    r_minus_q = bounds(add(scale(m, 2), scale(xk, -1)), xy)[0]
    g_linear = 4*r_minus_q-max(0, s_hi-4*target/(1-a))
    g_quad = 4*(1+target)
    g0 = n0*(g_quad*n0+g_linear)
    g_prime = 2*g_quad*n0+g_linear
    assert n0 >= 0 and g0 >= 0 and g_prime > 0
    assert r_hi > 0 and 0 <= f0 < s_hi
    quota_increment = r_hi*bounds(x, mul(y, yk))[1]/g_prime
    assert quota_increment > 0

    q_low = (F(1, 2)-b)/(1-b)
    B_low = target/(1-a)**2
    slope = q_low+B_low*s_hi/(s_hi-f0)**2
    intercept = -B_low*f0**2/(s_hi-f0)**2
    gamma = bounds(add(ym, scale(xk, -ALPHA/2)), mul(x, yy))[0]
    assert q_low > 0 and B_low > 0 and slope > 0

    endpoints = []
    for P in (P0, P1):
        cap_i = I-PENALTY*(P-P0)
        # x_times_quota_cost = x(T-cap_i+j_*).
        x_times_quota_cost = add(scale(x, target-cap_i), ym)
        price = add(scale(xk, 2*(P-cap_i-target)), scale(xy, 2*(cap_i-target)))
        compensated = max(0, bounds(add(price, scale(ym, -1)), xxk)[1])
        level = add(xxk, scale(x_times_quota_cost, -2))
        upper_J = bounds(mul(m, level), mul(xy, xxk))[1]+compensated*n0
        upper_derivative = bounds(add(level, scale(ym, -2)), mul(xxk, yy))[1]+compensated*quota_increment
        cost = mul(x, add((cap_i,), scale(k, 2*P)))
        demand = bounds(add(scale(y, 2*target), scale(cost, -1)), scale(mul(yk, k), 2))[0]
        lower_J = slope*min(gamma, demand)+intercept
        assert upper_derivative < 0 and lower_J > upper_J
        endpoints.append({"P": P, "gap": lower_J-upper_J, "slope_upper": upper_derivative, "demand": demand})
    return {"x": [a, b], "n0": n0, "f0": f0, "epsilon": eps, "g_at_contact": g0,
            "g_prime": g_prime, "s_hi": s_hi, "line_slope": slope, "endpoints": endpoints}


def replay(target, floor, sources, adversary):
    psi = F(3, 2)*ALPHA**2-F(5, 4)*ALPHA+F(9, 32)
    assert F(1, 3) < ALPHA < LEFT and psi < target and F(3, 128) < target < F(1, 32)
    value, derivative = degree_quadratic(target, LEFT, ETA)
    assert (ETA-EPS)**2 < 32*target*EPS and 0 < EPS < ETA
    assert value < 0 < derivative and 2/(1+4*target)-8 < 0
    name = f"joint_budget_{target.numerator}_{target.denominator}_3197_20000_8.json"
    archive = sources[name]
    assert archive["count"] == 8 and F(archive["target"]) == target and tuple(map(F, archive["P"])) == (P0, P1)
    assert F(adversary["target"]) == target
    published, = [result["cells"] for result in archive["results"] if F(result["penalty"]) == PENALTY]
    ends = [LEFT+(RIGHT-LEFT)*F(index, 8) for index in range(9)]
    cells = []
    for a, b, row, rival in zip(ends[:-1], ends[1:], published, adversary["intervals"], strict=True):
        assert tuple(map(F, row["x"])) == (a, b) and row["state"] == "closed"
        checked = check_cell(a, b, target, F(row["n0"]), F(row["tangent"]))
        assert [end["gap"] for end in checked["endpoints"]] == list(map(F, row["endpoint_gaps"]))
        assert [end["demand"] for end in checked["endpoints"]] == list(map(F, row["endpoint_demands"]))
        assert [end["slope_upper"] for end in checked["endpoints"]] == [F(end["price_slope_upper"]) for end in rival["endpoints"]]
        cells.append(checked)
    gap = min(endpoint["gap"] for cell in cells for endpoint in cell["endpoints"])
    assert gap == F(adversary["min_gap"]) and gap > floor
    return {"target": target, "minimum_gap": gap, "endpoint_checks": 16, "intervals": cells}


def scope_checks(sources):
    assert LEFT < RIGHT < F(1, 2) and F(1, 25) < FLOOR < I-PENALTY*(P1-P0) < I < P0 < P1
    assert REGIONAL < B08 < TARGET < BASE
    b08 = sources["../b08/discovery_auditor.json"]
    b03 = sources["../b03/discovery_auditor.json"]
    assert F(b08["candidate"]["formulas"][0]["constant"]) == B08 and F(b08["domain"]["box"][2][1]) == P0
    assert F(b03["candidate"]["formulas"][0]["constant"]) == TARGET and F(b03["domain"]["box"][0][1]) == FLOOR
    assert F(sources["coverage_start.json"]["matrix"]["threshold"]) == BASE
    assert BASE-REGIONAL == F(1101, 20000000)
    assert TARGET-REGIONAL == F(101, 20000000)
    assert B08-REGIONAL == F(91, 20000000)

    bound, _, domain = proposal()
    reference = diff_dominance_check(bound, predecessors(), domain)
    assert reference.improves and {(r.relation, r.incumbent) for r in reference.regimes} == {
        ("stronger", "b09-composition-reference"),
    }
    assert set(reference.incompatible) == {"b08-tighter-uniform-central-density-tail", "b03-full-low-cut-guard"}
    x, P = (LEFT+RIGHT)/2, (P0+P1)/2
    cap_i = I-PENALTY*(P-P0)
    equality = (x, cap_i, P)
    assert domain.contains(equality) and domain.constraints[-1](equality) == 0
    assert not domain.contains((x, (cap_i+I)/2, P))
    assert not domain.contains((x, cap_i, P0))
    assert not domain.contains((x, FLOOR, P))
    assert not domain.contains((LEFT, cap_i, P)) and not domain.contains((RIGHT, cap_i, P))
    assert domain.contains((x, I-PENALTY*(P1-P0), P1))
    return {"gain_vs_universal": BASE-REGIONAL, "gain_vs_composition": TARGET-REGIONAL,
            "numerical_difference_vs_disjoint_b08": B08-REGIONAL, "disjoint_predecessors": reference.incompatible,
            "budget_equality_point_scalar_only": equality, "budget_complement": COMPLEMENT, "global_coverage": 0}


def checks():
    if not __debug__:
        raise ValueError("The audit requires exact assertions.")
    sources = check_sources()
    adversary = sources["checks_adversary.json"]["checks"]
    arithmetic = [replay(t, gap, sources, report) for (t, gap), report in
                  zip(((TARGET, F(69, 100000)), (REGIONAL, F(25, 100000))), adversary, strict=True)]
    return {"brief_sha256": BRIEF, "arithmetic": arithmetic, **scope_checks(sources)}


def verify_discovery(candidate, semantic, domain, certificate):
    if (candidate, semantic, domain) != proposal() or certificate != EVIDENCE:
        return {"verified": False, "code": "b09-discovery-scope-mismatch"}
    try:
        result = checks()
    except (AssertionError, ArithmeticError, KeyError, OSError, ValueError) as error:
        return {"verified": False, "code": "b09-independent-replay-failed", "detail": str(error)}
    return {"verified": True, "code": "b09-exact-dense-core-joint-budget-ceiling", "threshold": str(REGIONAL),
            "external": list(EXTERNAL), "gain_vs_universal": str(result["gain_vs_universal"]),
            "budget_complement": COMPLEMENT, "global_coverage": 0}


def rejection_checks():
    bound, semantic, domain = proposal()
    mutations = (
        (bound, replace(semantic, scope=Scope.UNIVERSAL), domain, EVIDENCE),
        (bound, replace(semantic, external=()), domain, EVIDENCE),
        (bound, semantic, replace(domain, strict=domain.strict[:-1]), EVIDENCE),
        (bound, semantic, replace(domain, constraints=domain.constraints[:-1]), EVIDENCE),
        (replace(bound, hypotheses=bound.hypotheses-{next(h for h in DENSE if h.startswith("all-minimum"))}),
         semantic, domain, EVIDENCE),
        (replace(bound, formulas=(Affine(REGIONAL-F(1, 10**8), (0, 0, 0)),)), semantic, domain, EVIDENCE),
        (bound, semantic, domain, {**EVIDENCE, "budget_complement": "closed"}),
    )
    assert all(not verify_discovery(*arguments)["verified"] for arguments in mutations)
    return len(mutations)


if __name__ == "__main__":
    print(json.dumps({**checks(), "scope_mutations_rejected": rejection_checks()}, indent=2, default=str))
