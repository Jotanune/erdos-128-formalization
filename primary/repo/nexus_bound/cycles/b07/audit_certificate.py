"""Independent rational enclosure and scoped beta comparison for B07."""

from dataclasses import dataclass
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
BRIEF = "20b4f72fc9dc4e02d423e0019d042a263589d19e03853634d4e1c384501a9b70"
KEY = "caa171c176c265f1d8d0c2cd5da0ba485d12bb717f79fc4bd0ab815fd7b9dc00"
BRANCH = "b07-interior-same-cut-right-mass"
TOPIC = "weighted-half-energy-in-b07-interior-right-mass"
BASE, TARGET, TIGHTER = F(49, 2000), F(489, 20000), F(488999, 20000000)
CUT_FLOOR, I, P = F(411, 10000), F(2, 47), F(3197, 20000)
ALPHA, HALF = F(919, 2500), F(1, 2)
LEFT, JOIN, EXTERIOR = F(4339, 10000), F(219, 500), F(23, 50)
BASE_HYPOTHESES = frozenset(("finite-simple-triangle-free-graph", "normalized-nonnegative-capacities",
                             "same-optimal-cut"))
INTERIOR = "all-minimum-cut-smaller-masses-in-(3/8,23/50)"
EXTERNAL = (
    "Balogh–Clemen–Lidický, Max Cuts in Triangle-free Graphs, arXiv:2103.14179v1, Theorem 1.2(a,b)",
    "Balogh–Clemen–Lidický, 10 Problems for Partitions of Triangle-free Graphs, arXiv:2203.15764v1, "
    "Theorems 1.1 and 1.6 via the weighted C26 centered law",
)
PINS = {
    "nexus_bound/cycles/b07/brief_auditor.json": "8d2caa6685e3e14d706e76d91afc979ebfdcd365cd7db56de6eeb44f1417031f",
    "nexus_bound/cycles/b07/adversary.md": "87d2141c29696bb745ce20994b067c8e0b48278407fb29afaf7e95733bcd9c90",
    "nexus_bound/cycles/b07/handoff_adversary.json": "85afe9086b7739ef460e7b47aaeaca176f9253f6c645f4ca550d8ba6a098197b",
    "nexus_bound/cycles/b04/screen_certificate.json": "69b468fbbbddf9c1f7835a0dd72cd975272c4cbfeccded79f9ab87ce69de7f37",
    "nexus_bound/cycles/b06/complement_budget_consumer_probe.json": "eb7bf9f9345265c6bae9b28ef45b06f909c356017816f7ad79607a406118d90f",
    "nexus_bound/cycles/b03/certify_receipt_formalizer.json": "57f0e7adefef656da380ce1628b05e5e9947953e1582bdd756544e6d193c9737",
    "nexus_bound/cycles/b05/audit.md": "d4d3bed3702a3c66e7ed8695bcfe3529320c02928b9eeabef13dfd3ae631874a",
    "nexus_bound/PINCH_POINT_AUDIT.md": "476b23398dbc188dc2014c21bc6bfa466b4ee8a4387d33ee64ec40feeea5e039",
    "Investigacion_Posterior/26_cota_cubica.md": "893733fb2b26e667d83359bef092ad5f5041b6783bdfee389bb4f548c24d4bcf",
    ".aporithm/research/PAPER_FORMALIZACION_ERDOS128/proof_audit/MAPA_COMPLETO_DE_LA_PRUEBA.md":
        "d9a02174d415d1a7caf7873550c634852a15929d38d139d7c925ecdd7a70d391",
}
EVIDENCE = {
    "kind": "b07-audited-uniform-right-interior-mass",
    "audit": "cycles/b07/audit.md",
    "audit_sha256": "5ad428e077fa8f7b011b21839777f773ef6b9d69e60cdb5a6d01e64bae5491c7",
    "arithmetic": "cycles/b07/audit_certificate.py",
    "external": list(EXTERNAL),
    "campaign_target": str(TARGET),
    "discovery_target": str(TIGHTER),
    "comparison": "Uniform ceilings on the B05 interior right-mass subproblem; local predecessors retain their scope.",
    "global_coverage": 0,
}


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    @staticmethod
    def point(value):
        return value if isinstance(value, Interval) else Interval(F(value), F(value))

    def __add__(self, other):
        other = self.point(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.point(other)

    def __rsub__(self, other):
        return self.point(other) + -self

    def __mul__(self, other):
        other = self.point(other)
        candidates = (self.lo * other.lo, self.lo * other.hi,
                      self.hi * other.lo, self.hi * other.hi)
        return Interval(min(candidates), max(candidates))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.point(other)
        assert other.lo > 0
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return self.point(other) / self


def compact_cell(T, x):
    """Direct product enclosures from physical variables; each cell is closed."""
    y, k = 1-x, HALF-x
    y2 = y*y
    q, p, h = k/y, 1/(2*y), x/y
    j0, jcap = T*y/x, I+x*k/2-T
    mu_lower = (T/(x*y)).lo
    r_upper = (2*jcap/y2).hi
    s_upper = ((jcap-T)/(y*k)).hi
    q_slack = 8*T/(1+4*T)-q.hi
    variance_floor = 4*(2*mu_lower-q.hi)-max(0, s_upper-(8*T*p).lo)
    assert q_slack > 0 and variance_floor > 0

    t0 = (T/x-I)/(y*k)
    cap_price = (((P-I+j0-T)/y2-t0)/p/h).hi
    tail_slope = max(0, cap_price)*r_upper*(x/(y2*k)).hi/variance_floor
    derivative_upper = ((1-2*(T-I+2*j0)/(x*k))/y2).hi + tail_slope
    J_upper = (j0/y2*(1-2*(T/x-I)/(x*k))).hi
    assert derivative_upper < 0

    gamma_lower = (T/(x*y)-ALPHA*q/(2*y)).lo
    base_upper = (x*(I+2*k*P)/(2*y)).hi
    debt_lower = ((T-base_upper)/(k*k)).lo
    K_lower = min(gamma_lower, debt_lower)
    assert 0 < K_lower < s_upper
    linear_gap = mu_lower*K_lower/s_upper-J_upper
    convex_gap = q.lo*K_lower+(T/y2).lo*K_lower/(s_upper-K_lower)-J_upper
    assert 0 < linear_gap and 0 < convex_gap
    cut_surplus = (T/x-x*k/2).lo-CUT_FLOOR
    assert cut_surplus > 0
    return {"q_guard_slack": q_slack, "D_lower": variance_floor,
            "negative_price_slope_slack": -derivative_upper,
            "K_lower": K_lower, "linear_gap_in_normalized_J": linear_gap,
            "convex_gap_in_normalized_J": convex_gap,
            "derived_i_floor_surplus_over_411_10000": cut_surplus}


def cubic_value(x, i, P, constant):
    y, k = 1-x, HALF-x
    return (x*(i+2*k*P)/2+constant*k**3)/y


def proof_at(T):
    assert F(1, 25) < CUT_FLOOR < I
    assert F(3, 8) < LEFT < JOIN < EXTERIOR < HALF
    assert ALPHA < F(3, 8) and 3*F(3, 8)-F(5, 4) < 0
    alpha_gap = T - (3*ALPHA**2/2 - 5*ALPHA/4 + F(9, 32))
    assert F(3, 128) < T and alpha_gap > 0

    cells = 256
    grid = [LEFT+(JOIN-LEFT)*F(index, cells) for index in range(cells+1)]
    checks = [compact_cell(T, Interval(a, b)) for a, b in zip(grid, grid[1:])]
    minima = {name: min(result[name] for result in checks) for name in checks[0]}
    for point in (LEFT, JOIN):
        compact_cell(T, Interval.point(point))

    # Multiplied gap 12(1+z) (T - cubic ceiling). Its derivative is
    # 12T - 6(P-I) + 12Pz - 3z^2, with 0 <= z <= 1-2*JOIN.
    z_join = 1-2*JOIN
    assert z_join == F(31, 250) and HALF-JOIN == z_join/2
    derivative_upper = 12*T - 6*(P-I) + 12*P*z_join
    cubic_gap = T-cubic_value(JOIN, I, P, F(1, 3))
    assert derivative_upper < 0 and cubic_gap > 0 and T > I/2

    # Independent exterior replay of the proportional/completion bound.
    exterior_gap = 4*T*(1-EXTERIOR)**2+T-I-EXTERIOR*(HALF-EXTERIOR)/2
    exterior_slope = EXTERIOR-F(1, 4)-8*T*(1-EXTERIOR)
    assert exterior_gap > 0 and exterior_slope > 0 and 8*T+1 > 0
    return {"T": T, "alpha_margin": alpha_gap, "closed_compact_cells": cells,
            "compact_minima": minima, "cubic_join_gap_in_beta": cubic_gap,
            "cubic_derivative_upper": derivative_upper, "exterior_gap_in_j": exterior_gap,
            "exterior_slope": exterior_slope}


def upper(name, level, *guards):
    return Bound(name, TOPIC, "upper", "min", (Affine(level, (F(0), F(0))),), BASE_HYPOTHESES.union(guards))


def predecessors():
    # Include the sealed B07 statement itself as a conservative comparison at its
    # original target. Guarded predecessors constrain their individual regimes.
    return (
        upper("accepted-universal-49-over-2000", BASE),
        upper("b07-sealed-original-uniform-target", TARGET),
        upper("b03-certified-low-cut", TARGET, "i<=411/10000"),
        upper("b02-compact-cut-guard", F(2449, 100000), "i<=103/2500"),
        upper("b05-certified-high-cut-exterior", TARGET, "selected-x<=3/8-or-x>=23/50"),
        upper("b05-audited-tighter-lower-root", TIGHTER, "1/3<=selected-x<=3/8"),
        upper("archived-low-cut-energy", F(3, 125), "i<=1/25"),
        upper("archived-density-extremes-plus-low-cut", F(3, 125), "rho<1243/5000-or-rho>3197/10000"),
        upper("archived-proportional-low-density", F(3, 125), "rho<=24/125"),
        upper("archived-theorem-36-1", F(1, 50), "rho<=383/2000"),
        upper("archived-left-mass-proportional", F(9, 376), "x<=1/3"),
        upper("archived-right-mass-envelope", F(6081, 254552), "x>=23/50"),
        upper("archived-balanced-endpoint", F(1, 47), "x=1/2"),
        upper("archived-alpha-baseline", F(4897787, 200000000), "alpha>=3673/10000"),
        upper("archived-alpha-first-step", F(152779, 6250000), "alpha>=919/2500"),
        upper("archived-alpha-three-eighths", F(3, 128), "alpha>=3/8"),
        upper("archived-v6-1221-over-50000", F(1221, 50000), "in-v6-box"),
        upper("archived-c26-uniform-right-of-join", cubic_value(JOIN, I, P, F(1, 3)), "x>=219/500"),
    )


def proposal():
    domain = Domain(("x", "i"), ((LEFT, EXTERIOR), (CUT_FLOOR, I)), strict=(
        Affine(EXTERIOR, (F(-1), F(0))), Affine(-CUT_FLOOR, (F(0), F(1))),
    ))
    candidate = upper("b07-tighter-uniform-interior-right-mass", TIGHTER, INTERIOR)
    return (candidate, SemanticClaim(Scope.RESTRICTED, LedgerScope.EXTERNAL, 1,
                                     tuple(sorted(candidate.hypotheses)), EXTERNAL), domain)


def check_sources():
    sources = {}
    for path, digest in {**PINS, "nexus_bound/"+EVIDENCE["audit"]: EVIDENCE["audit_sha256"]}.items():
        raw = (PROJECT/path).read_bytes()
        assert sha256(raw).hexdigest() == digest, path
        if path.endswith(".json"):
            sources[Path(path).name] = json.loads(raw)
    brief = sources["brief_auditor.json"].copy()
    assert brief.pop("brief_sha256") == identity(brief) == BRIEF
    assert brief["role"] == "auditor" and brief["obligation_key"] == KEY
    active = brief["context"]["active_candidate"]
    handoff = sources["handoff_adversary.json"]
    assert active["branch"] == BRANCH and active["receipt_ref"] == handoff["output_ref"]
    assert active["obligation_key"] == handoff["obligation_key"] == KEY and handoff["outcome"] == "survived"
    assert active["promotable"] and active["analytic_channel"] == "independent"
    return sources


def comparison(sources):
    low_cut = sources["certify_receipt_formalizer.json"]
    assert low_cut["verified"] and F(low_cut["verification"]["arithmetic"]["cut_cap"]) == CUT_FLOOR
    screen = sources["screen_certificate.json"]
    probe = sources["complement_budget_consumer_probe.json"]
    assert F(screen["target"]) == TARGET and len(screen["remaining"]) == probe["tested"] == 133
    covered_by_b06 = {(row["archive_index"], row["path"]) for row in probe["covered"]}
    touched = []
    for row in screen["remaining"]:
        a, b = map(F, row["box"][0])
        if max(a, LEFT) < min(b, EXTERIOR):
            key = (row["archive_index"], row["path"])
            assert a < LEFT < b < EXTERIOR and key not in covered_by_b06
            touched.append(key)
    assert len(touched) == 9 and len(covered_by_b06) == 20

    tilt = F(1, 42)
    tilted_floor = F(1, 25)/(1-tilt)**2
    strict_P = (P-tilt**2/4)/(1-tilt**2)
    assert CUT_FLOOR < tilted_floor < I and strict_P == F(1408627, 8815000) < P
    z = 1-2*LEFT
    assert 0 < z < F(1, 3) and 2*TIGHTER+(2*TIGHTER-F(1, 6))*z > 0
    old_cubic = cubic_value(LEFT, I, strict_P, F(163, 500))
    assert old_cubic-TARGET == F(2820503833776883, 23453806050000000000) > 0

    bound, _, domain = proposal()
    result = diff_dominance_check(bound, predecessors(), domain)
    assert result.improves and {regime.relation for regime in result.regimes} == {"stronger"}
    assert {regime.incumbent for regime in result.regimes} == {"b07-sealed-original-uniform-target"}
    assert TIGHTER < TARGET < BASE and TARGET-TIGHTER == F(1, 20000000)
    return {"registered_scope": "uniform ceiling, every minimum cut in the B05 interior and selected x in [4339/10000,23/50)",
            "minimum_uniform_gain_over_conservative_target": TARGET-TIGHTER,
            "minimum_uniform_gain_over_universal_base": BASE-TIGHTER,
            "B04_C26_same_endpoint_ceiling_minus_target_in_beta": old_cubic-TARGET,
            "C26_prior_guard_right_of_join": cubic_value(JOIN, I, P, F(1, 3)),
            "prior_pending_boxes_intersected": touched, "prior_pending_boxes_wholly_paid": 0,
            "B06_fast_exclusions": len(covered_by_b06), "global_coverage": 0}


def checks():
    if not __debug__:
        raise ValueError("The audit requires assertions.")
    sources = check_sources()
    return {"brief_sha256": BRIEF, "prior_sources_sha256": PINS,
            "exact_reconstructions": [proof_at(T) for T in (TARGET, TIGHTER)],
            "comparison": comparison(sources),
            "remaining_interior": "3/8 < x < 4339/10000 for every minimum cut"}


def verify_discovery(candidate, semantic, domain, certificate):
    if (candidate, semantic, domain) != proposal() or certificate != EVIDENCE:
        return {"verified": False, "code": "b07-discovery-scope-mismatch"}
    try:
        audit = checks()
    except (AssertionError, ArithmeticError, ImportError, KeyError, OSError, ValueError) as error:
        return {"verified": False, "code": "b07-independent-replay-failed", "detail": str(error)}
    comparison_result = audit["comparison"]
    return {"verified": True, "code": "b07-exact-tighter-uniform-regional-beta-ceiling",
            "uniform_gain_over_conservative_target": str(comparison_result["minimum_uniform_gain_over_conservative_target"]),
            "uniform_gain_over_accepted_base": str(comparison_result["minimum_uniform_gain_over_universal_base"]),
            "prior_pending_boxes_intersected": len(comparison_result["prior_pending_boxes_intersected"]),
            "external": list(EXTERNAL), "global_coverage": 0}


if __name__ == "__main__":
    from dataclasses import replace

    evidence = checks()
    candidate, semantic, domain = proposal()
    mutations = (
        (candidate, replace(semantic, scope=Scope.UNIVERSAL), domain, EVIDENCE),
        (candidate, semantic, replace(domain, strict=()), EVIDENCE),
        (replace(candidate, formulas=(Affine(TIGHTER-F(1, 10**7), (F(0), F(0))),)), semantic, domain, EVIDENCE),
        (candidate, semantic, domain, {**EVIDENCE, "global_coverage": 1}),
    )
    assert all(not verify_discovery(*mutation)["verified"] for mutation in mutations)
    print(json.dumps({**evidence, "scope_mutations_rejected": len(mutations)}, indent=2, default=str))
