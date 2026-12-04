"""Independently replay B08 and verify the registered regional beta ceiling."""

from dataclasses import replace
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

from nexus.dominance import Affine, Bound, Domain, diff_dominance_check
from nexus.formats import identity
from nexus.leverage import Scope
from nexus.semantic import LedgerScope, SemanticClaim


HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
PROJECT = LAB.parent
BRIEF = "054f57cabb1dc2679afed4dc1ffcd0e6eb0fdfc2e20885ab861a0b96a36c2da8"
KEY = "e5ff8a769f1b33f23b7cc4fcfdd5f0aadb7c24a3819628bf37aa05297148ea81"
BRANCH = "b08-core-same-cut-density-tail"
TOPIC = "weighted-half-energy-in-b08-central-density-tail"
BASE, T, REGIONAL = F(49, 2000), F(489, 20000), F(48899, 2000000)
LEFT, RIGHT, HALF = F(3, 8), F(4339, 10000), F(1, 2)
I_FLOOR, I, CAP = F(411, 10000), F(2, 47), F(151, 1000)
ALPHA, ETA, EPS = F(919, 2500), F(1, 100), F(13, 100000)
BL, TH36 = F(1243, 10000), F(383, 4000)
EXTERNAL = ("Balogh–Clemen–Lidický, Max Cuts in Triangle-free Graphs, arXiv:2103.14179v1, Theorem 1.2(a)",)
BASE_HYPOTHESES = frozenset(("finite-simple-triangle-free-graph", "normalized-nonnegative-capacities",
                             "same-optimal-cut"))
HYPOTHESES = BASE_HYPOTHESES | {
    "all-minimum-cut-smaller-masses-in-(3/8,4339/10000)", "i>411/10000", "P=E(w)<=151/1000",
}
PINS = {
    "nexus_bound/cycles/b08/brief_auditor.json": "25bbde33a4776b5e04e599cbe2c22877f1ddd941d3c71b015a70b2d44b66eee3",
    "nexus_bound/cycles/b08/gate_strategist.json": "2d1aa8d86cafa5c291e557b34f032e4ff43580f08c560eee7e17346bec0d7219",
    "nexus_bound/cycles/b08/handoff_adversary.json": "cd13482d93ba7e462198963e63aaa0d91aba57d59517dde178ddab73c597ffaf",
    "nexus_bound/cycles/b08/adversary.md": "0dc77e458370311816a3fb745f5eb6da463f3fec926d550991805850561cc1fb",
    "nexus_bound/cycles/b08/checks_adversary.json": "02e65bd38ca6a3bfae368667be51cf075326ddf9e0dafcfbf3e473c944ca326f",
    "nexus_bound/cycles/b08/stress_adversary.json": "05b7eb8f8da9ef3a4d71789e5b450775e8aaaf474e5f7ffcbf6f92e4767da98e",
    "nexus_bound/cycles/b07/obligation_core.json": "b6a0c89fbc995007e9628bad675f9662b59686e89b6021d8a677f7bc39ebe435",
    "nexus_bound/cycles/b07/tree_end.json": "d8d52203c6d51795b4c3ac293786988babf8d29ef22c4bd021f6082c4b34b19b",
    "nexus_bound/cycles/b07/audit.md": "5ad428e077fa8f7b011b21839777f773ef6b9d69e60cdb5a6d01e64bae5491c7",
    "nexus_bound/cycles/b07/link_receipt_formalizer.json": "076ddf6029cce9e6ffbf290dd8d43744a5fd4637804d596b0ab7410897631313",
    "nexus_bound/cycles/b04/screen_certificate.json": "69b468fbbbddf9c1f7835a0dd72cd975272c4cbfeccded79f9ab87ce69de7f37",
    "nexus_bound/cycles/b06/complement_budget_consumer_probe.json": "eb7bf9f9345265c6bae9b28ef45b06f909c356017816f7ad79607a406118d90f",
    "nexus_bound/PINCH_POINT_AUDIT.md": "476b23398dbc188dc2014c21bc6bfa466b4ee8a4387d33ee64ec40feeea5e039",
    "Investigacion_Posterior/36_atlas_y_certificado.md": "3046d24c93298fbb78e167ed1008c0461b1fb0de1b3b3ed441e63c153a9c6620",
    ".aporithm/research/PAPER_FORMALIZACION_ERDOS128/proof_audit/MAPA_COMPLETO_DE_LA_PRUEBA.md":
        "d9a02174d415d1a7caf7873550c634852a15929d38d139d7c925ecdd7a70d391",
}
EVIDENCE = {
    "kind": "b08-audited-central-density-regional-ceiling",
    "audit": "cycles/b08/audit.md",
    "audit_sha256": "7ae4a35f0b39c1c8d431b545616a797409547c57e6b39cdd20ff61396510b990",
    "arithmetic": "cycles/b08/audit_certificate.py",
    "external": list(EXTERNAL),
    "campaign_target": str(T),
    "discovery_target": str(REGIONAL),
    "normalization": "physical mass 1/2; unordered edges once; oriented density rho=2P",
    "density_complement": "P > 151/1000 at beta < 489/20000 in the same B07 core",
    "global_coverage": 0,
}


def upper(name, ceiling, hypotheses):
    return Bound(name, TOPIC, "upper", "min", (Affine(ceiling, (F(0),)*3),), hypotheses)


def predecessors():
    return (
        upper("b08-universal-accepted-base-on-core", BASE, BASE_HYPOTHESES),
        upper("b08-sealed-regional-target", T, HYPOTHESES),
        upper("theorem-36-1-in-unordered-density", F(1, 50), BASE_HYPOTHESES | {"P<=383/4000"}),
        upper("bcl-low-density-and-L09", F(3, 125), BASE_HYPOTHESES | {"P<=1243/10000"}),
    )


def proposal():
    return (
        upper("b08-tighter-uniform-central-density-tail", REGIONAL, HYPOTHESES),
        SemanticClaim(Scope.RESTRICTED, LedgerScope.EXTERNAL, 1, tuple(sorted(HYPOTHESES)), EXTERNAL),
        Domain(("x", "i", "P"), ((LEFT, RIGHT), (I_FLOOR, I), (I_FLOOR, CAP)),
               constraints=(Affine(F(0), (F(0), F(-1), F(1))),),
               strict=(Affine(-LEFT, (F(1), F(0), F(0))), Affine(RIGHT, (F(-1), F(0), F(0))),
                       Affine(-I_FLOOR, (F(0), F(1), F(0))))),
    )


def pinned(relative, digest):
    raw = (PROJECT / relative).read_bytes()
    assert sha256(raw).hexdigest() == digest, relative
    return json.loads(raw) if relative.endswith(".json") else None


def check_sources():
    audit = "nexus_bound/" + EVIDENCE["audit"]
    sources = {Path(name).name: pinned(name, digest) for name, digest in (PINS | {audit: EVIDENCE["audit_sha256"]}).items()}
    brief = sources["brief_auditor.json"].copy()
    assert brief.pop("brief_sha256") == identity(brief) == BRIEF
    assert brief["role"] == "auditor" and brief["obligation_key"] == KEY
    active = brief["context"]["active_candidate"]
    gate, handoff = sources["gate_strategist.json"], sources["handoff_adversary.json"]
    campaign = gate["campaign"]
    assert BRANCH == active["branch"] == campaign["branch"]
    assert KEY == active["obligation_key"] == campaign["obligation_key"] == handoff["obligation_key"]
    assert active["receipt_ref"] == gate["event_ref"] == handoff["output_ref"]
    assert active["promotable"] and active["analytic_channel"] == "independent" and handoff["outcome"] == "survived"
    assert gate["decision"]["code"] == "deduction_verified" and gate["evaluation_count"] == 0
    assert campaign["claim"] == active["claim"] and campaign["purpose"] == "reduction"
    assert active["scope"] == campaign["scope"] == "universal"
    assert frozenset(active["hypotheses"]) == frozenset(campaign["hypotheses"]) == BASE_HYPOTHESES
    params = campaign["parameters"]
    assert params["edge_count"] == "unordered-once" and F(params["mass_quota"]) == HALF
    assert F(params["target"]) == T and F(params["uniform_regional_comparator"]) == REGIONAL
    assert F(params["strict_cut_floor"]) == I_FLOOR and tuple(map(F, params["strict_mass_band"])) == (LEFT, RIGHT)
    assert F(params["density_cap"]) == CAP and params["density_complement"] == "P>151/1000"
    assert params["x_intervals"] == 8
    sources.update({name: pinned("nexus_bound/cycles/b08/"+name, digest)
                    for name, digest in params["evidence_sha256"].items()})
    assert sources["checks_adversary.json"]["pinned_evidence"] == params["evidence_sha256"]
    assert sources["stress_adversary.json"]["two_block_checks"] == 36
    core = sources["obligation_core.json"]
    tree = sources["tree_end.json"]
    node = next(node for node in tree["nodes"] if node["key"] == KEY)
    assert node["status"] == "open" and KEY in tree["open_frontier"]
    for field in ("statement", "instance", "hypotheses", "representation", "quantifier", "parent_goal"):
        assert core[field] == node[field]
    assert node["quantifier"] == "forall"
    assert node["representation"] == "real weighted physical half of mass 1/2, each unordered edge counted once"
    link = sources["link_receipt_formalizer.json"]
    assert link["licensed"] and link["verification"]["verified"]
    assert node["parent_goal"] == link["goal"] and KEY in link["premises"]
    return sources


def poly_add(left, right):
    size = max(len(left), len(right))
    return tuple((left[index] if index < len(left) else 0) + (right[index] if index < len(right) else 0)
                 for index in range(size))


def poly_scale(poly, factor):
    return tuple(factor*coefficient for coefficient in poly)


def poly_mul(left, right):
    coefficients = [F(0)] * (len(left)+len(right)-1)
    for index, value in enumerate(left):
        for offset, factor in enumerate(right):
            coefficients[index+offset] += value*factor
    return tuple(coefficients)


def positive_ray_transform(numerator, denominator, left, right):
    """Bound N/D using the positive weights of u in x=(left+right*u)/(1+u)."""
    degree = max(len(numerator), len(denominator))-1
    root_powers, unit_powers = [(F(1),)], [(F(1),)]
    for _ in range(degree):
        root_powers.append(poly_mul(root_powers[-1], (left, right)))
        unit_powers.append(poly_mul(unit_powers[-1], (F(1), F(1))))

    def lift(poly):
        result = (F(0),)
        for power, coefficient in enumerate(poly):
            basis = poly_mul(root_powers[power], unit_powers[degree-power])
            result = poly_add(result, poly_scale(basis, coefficient))
        return result

    below = lift(denominator)
    assert all(coefficient > 0 for coefficient in below)
    ratios = [coefficient/divisor for coefficient, divisor in zip(lift(numerator), below, strict=True)]
    return min(ratios), max(ratios)


def shifted_at(target, a, eta):
    b, u = 4*target, target/(a*(1-a))
    top = 2*b+2*u+eta
    return u-b+top**2/(4*(1+b))-2*u*(2*u+eta), 1+top/(1+b)-8*u-2*eta


def cell(a, b, target, contact):
    """All scalar inputs are enclosed over one closed x interval after projecting j and L."""
    low_top, low_slope = shifted_at(target, a, 0)
    eps = F(0) if low_top < 0 < low_slope else EPS
    x, y, k = (F(0), F(1)), (F(1), F(-1)), (HALF, F(-1))
    xy, xk, yk, yy = poly_mul(x, y), poly_mul(x, k), poly_mul(y, k), poly_mul(y, y)
    xxk = poly_mul(x, xk)
    m = poly_add((target,), poly_scale(yk, -eps))  # j_* = y*m/x.
    j_cap = poly_add((I-target,), poly_scale(xk, HALF))
    ym = poly_mul(y, m)
    xt = poly_scale(x, target-I)

    def enclose(numerator, denominator):
        return positive_ray_transform(numerator, denominator, a, b)

    r_upper = enclose(poly_scale(j_cap, 2), yy)[1]
    s_upper = enclose(poly_add(j_cap, (-target,)), yk)[1]
    delta_floor = enclose(poly_add(poly_scale(m, 2), poly_scale(xk, -1)), xy)[0]
    d_floor = 4*delta_floor-max(0, s_upper-4*target/(1-a))
    g_const = 4+4*target
    g_contact = contact*(d_floor+g_const*contact)
    g_slope = d_floor+2*g_const*contact
    assert contact >= 0 and g_contact >= 0 and g_slope > 0 and r_upper > 0

    price_poly = poly_add(poly_add(poly_scale(xk, 2*(CAP-I-target)), poly_scale(xy, -2*(target-I))),
                          poly_scale(ym, -1))
    price_upper = max(0, enclose(price_poly, xxk)[1])
    level = poly_add(xxk, poly_scale(poly_add(xt, ym), -2))
    j_ceiling = enclose(poly_mul(m, level), poly_mul(xy, xxk))[1]
    j_slope = enclose(poly_add(level, poly_scale(ym, -2)), poly_mul(xxk, yy))[1]
    slope_ceiling = j_slope + price_upper*r_upper*enclose(x, poly_mul(y, yk))[1]/g_slope
    j_upper = j_ceiling+price_upper*contact

    gamma_floor = enclose(poly_add(ym, poly_scale(xk, -ALPHA/2)), poly_mul(x, yy))[0]
    mixed_cost = poly_mul(x, poly_add((I,), poly_scale(k, 2*CAP)))
    demand = poly_add(poly_scale(y, 2*target), poly_scale(mixed_cost, -1))
    needed_floor = enclose(demand, poly_scale(poly_mul(yk, k), 2))[0]
    f_floor = max(0, min(gamma_floor, needed_floor))
    assert 0 < f_floor < s_upper
    q_floor = (HALF-b)/(1-b)
    b_floor = target/(1-a)**2
    j_lower = q_floor*f_floor+b_floor*f_floor/(s_upper-f_floor)
    return {"x": [a, b], "epsilon": eps, "D_lower": d_floor, "n0": contact, "g_contact": g_contact,
            "g_slope": g_slope, "price_slope_upper": slope_ceiling, "F_lower": f_floor, "s_upper": s_upper,
            "J_lower": j_lower, "J_upper": j_upper, "gap": j_lower-j_upper}


def proof_at(target, sources):
    report = sources[f"density_cap_151_1000_8_T{target.numerator}_{target.denominator}.json"]
    assert F(report["P_cap"]) == CAP and F(report["target"]) == target
    psi = F(3, 2)*ALPHA**2-F(5, 4)*ALPHA+F(9, 32)
    assert F(1, 3) < ALPHA < LEFT and psi == F(152779, 6250000) < target
    assert F(3, 128) < target < F(1, 32)
    shift, shift_prime = shifted_at(target, LEFT, ETA)
    assert shift < 0 < shift_prime and 2/(1+4*target)-8 < 0
    assert 0 < EPS < ETA and (ETA-EPS)**2/4 < 8*target*EPS
    ends = [LEFT+(RIGHT-LEFT)*F(index, 8) for index in range(9)]
    cells = []
    for a, b, row in zip(ends[:-1], ends[1:], report["results"], strict=True):
        assert tuple(map(F, row["x"])) == (a, b) and row["state"] == "covered"
        cells.append(cell(a, b, target, F(row["n_guard"])))
    assert len(cells) == len(report["results"]) == 8
    assert all(result["price_slope_upper"] < 0 for result in cells)
    min_gap = min(result["gap"] for result in cells)
    expected = F(17, 10000) if target == T else F(169, 100000)
    adversary = sources["checks_adversary.json"]["base" if target == T else "regional"]
    assert min_gap > expected and F(adversary["min_gap"]) > expected
    return {"target": target, "min_gap": min_gap, "alpha_margin": target-psi, "intervals": cells}


def archive_overlap(sources):
    screen = sources["screen_certificate.json"]
    probe = sources["complement_budget_consumer_probe.json"]
    assert F(screen["target"]) == T and len(screen["remaining"]) == probe["tested"] == 133
    paid = {(row["archive_index"], row["path"]) for row in probe["covered"]}
    touched, whole = 0, 0
    witness = None
    for row in screen["remaining"]:
        key = (row["archive_index"], row["path"])
        if key in paid:
            continue
        mass, zeta, cut, cross = [tuple(map(F, axis)) for axis in row["box"]]
        a, b = max(mass[0], LEFT), min(mass[1], RIGHT)
        lo, hi = max(cut[0], I_FLOOR), cut[1]
        if a >= b or lo >= hi or lo+a*(1-a)*cross[0] >= CAP:
            continue
        touched += 1
        if mass == (a, b) and cut == (lo, hi) and hi+b*(1-b)*cross[1] <= CAP:
            whole += 1
        x, i = (a+b)/2, (lo+hi)/2
        k, y = HALF-x, 1-x
        upper_cross = min(cross[1], (CAP-i)/(x*y))
        if upper_cross <= cross[0]:
            continue
        L = (cross[0]+99*upper_cross)/100
        P = i+x*y*L
        old = x*(i+2*k*P)/(2*y)+F(163, 500)*k**3/y
        candidate = (x, i, P)
        if witness is None and old > T and BL < P < CAP and proposal()[2].contains(candidate):
            witness = {"key": key, "x": x, "zeta": sum(zeta)/2, "i": i, "L": L, "P": P,
                       "B04_cubic_same_cut_ceiling_minus_target": old-T}
    assert (touched, whole) == (56, 0) and witness is not None
    return {"intersected_boxes": touched, "whole_original_boxes": whole, "scalar_witness": witness}


def checks():
    if not __debug__:
        raise ValueError("The audit requires exact assertions.")
    sources = check_sources()
    assert 2*TH36 == F(383, 2000) and 2*BL == F(1243, 5000) and 2*CAP == F(151, 500)
    assert TH36 < BL < CAP < F(3197, 20000) and F(1, 25) < I_FLOOR < I
    assert F(1, 50) < F(3, 125) < REGIONAL < T < BASE
    assert T-REGIONAL == F(1, 2000000) and BASE-REGIONAL == F(101, 2000000)
    candidate, _, domain = proposal()
    dominance = diff_dominance_check(candidate, predecessors(), domain)
    assert dominance.improves and {row.relation for row in dominance.regimes} == {"stronger"}
    assert {row.incumbent for row in dominance.regimes} == {"b08-sealed-regional-target"}
    assert set(dominance.incompatible) == {"theorem-36-1-in-unordered-density", "bcl-low-density-and-L09"}
    cap_point = ((LEFT+RIGHT)/2, (I_FLOOR+I)/2, CAP)
    assert domain.contains(cap_point) and not domain.contains((*cap_point[:2], CAP+F(1, 10**6)))
    assert not domain.contains((LEFT, *cap_point[1:])) and not domain.contains((RIGHT, *cap_point[1:]))
    assert not domain.contains((cap_point[0], I_FLOOR, CAP))
    wider = sources["density_cap_19_125_8.json"]
    assert F(wider["target"]) == T and F(wider["P_cap"]) == F(19, 125) > CAP
    assert sum(row["state"] == "open" for row in wider["results"]) == 4
    return {"brief_sha256": BRIEF, "arithmetic": [proof_at(T, sources), proof_at(REGIONAL, sources)],
            "archive_comparison": archive_overlap(sources), "density_36_1_cap": TH36, "BCL_low_cap": BL,
            "novel_density": "1243/10000 < P <= 151/1000 in the B07 core",
            "regional_gain": T-REGIONAL, "accepted_base_gain": BASE-REGIONAL,
            "density_complement": EVIDENCE["density_complement"], "global_coverage": 0}


def verify_discovery(candidate, semantic, domain, certificate):
    if (candidate, semantic, domain) != proposal() or certificate != EVIDENCE:
        return {"verified": False, "code": "b08-discovery-scope-mismatch"}
    try:
        audit = checks()
    except (AssertionError, ArithmeticError, KeyError, OSError, ValueError) as error:
        return {"verified": False, "code": "b08-independent-replay-failed", "detail": str(error)}
    return {"verified": True, "code": "b08-exact-central-density-regional-ceiling",
            "threshold": str(REGIONAL), "regional_gain": str(audit["regional_gain"]),
            "density_complement": audit["density_complement"], "external": list(EXTERNAL),
            "intersected_boxes": audit["archive_comparison"]["intersected_boxes"], "global_coverage": 0}


if __name__ == "__main__":
    results = checks()
    bound, semantic, domain = proposal()
    mutations = (
        (bound, replace(semantic, scope=Scope.UNIVERSAL), domain, EVIDENCE),
        (bound, replace(semantic, external=()), domain, EVIDENCE),
        (bound, semantic, replace(domain, strict=()), EVIDENCE),
        (bound, semantic, replace(domain, box=(*domain.box[:2], (I_FLOOR, F(19, 125)))), EVIDENCE),
        (replace(bound, formulas=(Affine(REGIONAL-F(1, 10**7), (F(0),)*3),)), semantic, domain, EVIDENCE),
        (bound, semantic, domain, {**EVIDENCE, "density_complement": "closed"}),
    )
    assert all(not verify_discovery(*arguments)["verified"] for arguments in mutations)
    print(json.dumps({**results, "scope_mutations_rejected": len(mutations)}, indent=2, default=str))
