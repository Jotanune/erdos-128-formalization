"""Independent exact verification of the B3 low-cut guard and its new band."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb, prod
from pathlib import Path

from nexus.dominance import Affine, Bound, Domain
from nexus.leverage import Scope
from nexus.semantic import LedgerScope, SemanticClaim


HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
PROJECT = LAB.parent
ARCHIVE = PROJECT / ".aporithm/research"
T = F(489, 20000)
I = F(411, 10000)
I0 = F(401, 10000)
T0 = F(3, 125)
JOIN = F(3, 8)
LEFT = (F(9, 32), -F(5, 4), F(3, 2))
RIGHT = (F(0), F(1, 4), -F(1, 2))
NAME = "b03-uniform-low-cut-extension"
TOPIC = "weighted-half-energy-in-first-step-low-cut-band"
HYPOTHESES = frozenset((
    "finite-simple-triangle-free-graph",
    "normalized-nonnegative-capacities",
    "same-optimal-cut",
))
SOURCES = {
    "nexus_bound/cycles/b03/strategy.md": "82dd020240325f96e6b551f96be6baa25bd9602966458bfe423b94ddf4eea708",
    ".aporithm/research/PAPER_FORMALIZACION_ERDOS128/proof_audit/MAPA_COMPLETO_DE_LA_PRUEBA.md":
        "d9a02174d415d1a7caf7873550c634852a15929d38d139d7c925ecdd7a70d391",
    ".aporithm/research/VALIDACION_NUCLEO_02450_20261121/PAQUETE_REVISION_PRIVADA_02450.md":
        "4686f6b9f50997e454a1b1650dbf8c04ea96e72b27cbee57dbdd2565cc280600",
    "Investigacion_Posterior/COTA_UNIVERSAL_Y_PRECIOS.tex":
        "bda2253ab64a69e5bc40422158ab7b87ce211d8807ee24b476928f08aef213b1",
    "nexus_bound/cycles/b02/compact_cut_guard.md": "3da21d36c6bc31568b342dbca758f5a2eeac731e30e9ddee7dfcec576f3066cf",
    "nexus_bound/cycles/b02/audit.md": "45b942df79c42e0430710fc39a1d3100373bbce7268c544af32f7e5eb4af9054",
    ".aporithm/research/COTA_GLOBAL_0249/COTA_POR_DOS_REFERENCIAS.md":
        "88e261d0b00b7c2722e4539c5ead45a8cccb7487e692dfb5c66f96910136efff",
    ".aporithm/research/COTA_GLOBAL_0249/AUDITORIA_ACOPLAMIENTO_DEL_CONTRASTE.md":
        "fb4078242ec07564a5e082a5e6c2cde8311a0b1ef9bf874dd9255c6acb2ba28c",
    "nexus_bound/PINCH_POINT_AUDIT.md": "476b23398dbc188dc2014c21bc6bfa466b4ee8a4387d33ee64ec40feeea5e039",
}
CHECKPOINT = ARCHIVE / "COMPLETADO_02445_20261121/ckpt_root1.json"
CHECKPOINT_HASH = "210eaa81ee571963bc8bade1d250f07cdff8a2923f94600101838964260687d3"
EVIDENCE = {
    "kind": "b03-audited-low-cut-extension",
    "audit": "cycles/b03/audit.md",
    "audit_sha256": "032db525ed2c7bfb83615dca3d8a522377fa2c847824cc85572411bd19de29cb",
    "arithmetic": "cycles/b03/audit_certificate.py",
    "scope": "401/10000 < i <= 411/10000",
    "conclusion": "beta < 489/20000",
    "full_guard": "0 <= i <= 411/10000 implies beta < 489/20000",
}


def evaluate(coefficients, x):
    value = F(0)
    for coefficient in reversed(coefficients):
        value = value * x + coefficient
    return value


def bernstein_lower(coefficients, a, b, pieces):
    """Lower bound by the least Bernstein coefficient on the rational partition."""
    degree = len(coefficients) - 1
    width = (b - a) / pieces
    lower = []
    for interval in range(pieces):
        start = a + interval * width
        powers = tuple(
            width**k * sum(coefficients[j] * comb(j, k) * start**(j - k)
                           for j in range(k, degree + 1))
            for k in range(degree + 1)
        )
        lower.append(min(sum(powers[k] * F(comb(j, k), comb(degree, k))
                             for k in range(j + 1))
                         for j in range(degree + 1)))
    return min(lower)


def density_checks(target, cap, ceiling, split):
    """Check the two available upper bounds for j in three intervals."""
    first = (ceiling - cap, -2 * ceiling, ceiling)
    left, right = tuple(
        (first[0] - psi[0] + target, first[1] - psi[1], first[2] - psi[2])
        for psi in (LEFT, RIGHT)
    )
    margins = (
        bernstein_lower(first, F(1, 3), split, 1),
        bernstein_lower(left, split, JOIN, 1),
        bernstein_lower(right, JOIN, F(1, 2), 128),
    )
    assert min(margins) > 0
    k = 4 * target
    # (1+k)(A-r²), where A is the maximum of the first quadratic.
    moment = (-k, 1 + 3 * k, -(3 + 4 * k))
    derivative_lower = moment[1] + 2 * moment[2] * ceiling
    moment_upper = evaluate(moment, ceiling) / (1 + k)
    assert 0 < k <= ceiling < 1 and derivative_lower > 0 and moment_upper < 0
    return {
        "density_ceiling": ceiling,
        "density_margins": margins,
        "moment_derivative_numerator_lower": derivative_lower,
        "moment_upper": moment_upper,
    }


def full_guard_checks():
    """Check the full low branch for the quantified proof in audit.md."""
    if not __debug__:
        raise ValueError("The rational audit requires assertions.")
    assert evaluate(LEFT, JOIN) == evaluate(RIGHT, JOIN) == F(3, 128)
    density = density_checks(T, I, F(83, 800), F(37, 100))
    left_gap, right_gap = (
        bernstein_lower((T, -I - psi[0], -psi[1], -psi[2]), lower, upper, 128)
        for psi, lower, upper in ((LEFT, F(1, 3), JOIN), (RIGHT, JOIN, F(1, 2)))
    )
    gaps = (T - 9 * I / 16, T - I / 2, left_gap, right_gap)
    assert min(gaps) > 0
    return {
        "cut_cap": I, "target": T, **density,
        "contradiction_gaps": gaps, "minimum_contradiction_gap": min(gaps),
    }


def historical_guard():
    density = density_checks(T0, I0, F(203, 2000), F(371, 1000))
    x_cap = F(43, 100)
    f = (F(0), I0 + RIGHT[0], RIGHT[1], RIGHT[2])
    derivative = tuple(j * f[j] for j in range(1, len(f)))
    derivative2 = tuple(j * derivative[j] for j in range(1, len(derivative)))
    assert max(9 * I0 / 16, I0 / 2) < T0
    assert evaluate(f, x_cap) < T0 and evaluate(derivative, x_cap) < 0
    assert all(evaluate(derivative2, x) < 0 for x in (x_cap, F(1, 2)))
    old_ceiling = T0 + x_cap * (I0 - F(1, 25))
    assert old_ceiling < T
    b2_cap = F(103, 2500)
    b2_target = F(2449, 100000)
    two_reference_cap = 1 / (25 * (1 - F(1, 42))**2)
    two_reference_target = F(31, 1250)
    v6_min_i = F(39953, 940000)
    assert F(1, 25) < I0 < I < min(b2_cap, two_reference_cap, v6_min_i)
    assert T < b2_target < F(49, 2000) < two_reference_target
    return {
        "historical_cut_cap": I0, "historical_bound_at_cut_cap": old_ceiling,
        "historical_density_and_moment": density,
        "b2_cut_cap": b2_cap, "b2_threshold": b2_target, "b2_threshold_gap": b2_target - T,
        "two_reference_cut_cap": two_reference_cap, "two_reference_threshold": two_reference_target,
        "v6_minimum_cut": v6_min_i,
    }


def profile_controls():
    """Check exact quotas and both energy formulas directly on weighted edges."""
    nu = tuple(F(w, 10) for w in (1, 1, 3, 1, 1, 1, 2, 0, 0))
    edges = ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (5, 6), (5, 7))
    neighborhoods = [set() for _ in nu]
    for u, v in edges:
        neighborhoods[u].add(v)
        neighborhoods[v].add(u)
    assert sum(nu) == 1 and all(not neighborhoods[u] & neighborhoods[v] for u, v in edges)
    y = F(5, 8)
    p = 1 / (2 * y)
    q = 1 - p

    def energy(profile):
        return sum(profile[u] * profile[v] for u, v in edges)

    mu = energy(nu)
    r = 2 * mu
    degrees = tuple(sum(nu[u] for u in neighbors) for neighbors in neighborhoods)
    incidence = tuple(sum(nu[u] * degrees[u] for u in neighbors)
                      for neighbors in neighborhoods)
    assert sum(w * d for w, d in zip(nu, degrees)) == r
    assert sum(w * e for w, e in zip(nu, incidence)) == sum(w * d*d for w, d in zip(nu, degrees))
    results = []
    for v, (d, e, neighbors) in enumerate(zip(degrees, incidence, neighborhoods)):
        assert e == sum(nu[u] * nu[t] for u, t in edges if u in neighbors or t in neighbors)
        profiles = {}
        if d <= q:
            profiles["complement"] = (
                tuple(F(0) if u in neighbors else y * p * w / (1 - d) for u, w in enumerate(nu)),
                y*y * (p / (1 - d))**2 * (mu - e),
            )
        if d >= q:
            profiles["removal"] = (
                tuple(y * w * (1 - q / d) if u in neighbors else y * w for u, w in enumerate(nu)),
                y*y * (mu - q * e / d),
            )
        if d == q:
            assert profiles["complement"] == profiles["removal"]
        for label, (profile, cost) in profiles.items():
            assert sum(profile) == F(1, 2) and energy(profile) == cost
            assert all(0 <= mass <= y * w for mass, w in zip(profile, nu))
            results.append((v, d, label, cost))
    assert 0 in degrees and any(0 < d < q for d in degrees) and q in degrees and max(degrees) > q
    return {"q": q, "controls": results}


def checkpoint_comparison():
    raw = CHECKPOINT.read_bytes()
    assert sha256(raw).hexdigest() == CHECKPOINT_HASH
    checkpoint = json.loads(raw)
    boxes = [tuple(tuple(map(F, interval)) for interval in box)
             for box, _ in checkpoint["pending_boxes"]]
    assert not checkpoint["complete"] and F(checkpoint["T"]) == T
    assert len(boxes) == checkpoint["pending"] == 123
    total_area = added = full_guard = F(0)
    clipped = 0
    witness = None
    for box in boxes:
        x_span, zeta_span, i_span, L_span = box
        area = prod(hi - lo for lo, hi in (x_span, zeta_span, L_span))
        i_lo, i_hi = i_span
        assert area > 0 and i_hi > i_lo >= F(1, 25)
        total_area += area * (i_hi - i_lo)
        full_guard += area * max(0, min(I, i_hi) - i_lo)
        lo, hi = max(I0, i_lo), min(I, i_hi)
        if lo >= hi:
            continue
        added += area * (hi - lo)
        clipped += 1
        x, zeta, i, cross_density = (sum(span) / 2 for span in (x_span, zeta_span, (lo, hi), L_span))
        rho = 2 * (i + x * (1 - x) * cross_density)
        alpha_parameter = F(11, 30)
        if (witness is None and F(1, 3) < x < F(23, 50)
                and F(1243, 5000) < rho < F(3197, 10000)
                and abs(x - F(411, 1000)) > F(1, 10**7)
                and alpha_parameter < F(3673, 10000) < F(919, 2500) < JOIN
                and T < evaluate(LEFT, alpha_parameter)):
            witness = {"x": x, "zeta": zeta, "i": i, "L": cross_density,
                       "rho": rho, "alpha_parameter": alpha_parameter}
    assert all(box[2][1] > I for box in boxes)
    assert clipped == 78 and witness is not None
    assert 0 < added < full_guard < total_area
    assert F(2, 47) > I
    return {
        "checkpoint_sha256": CHECKPOINT_HASH, "pending_boxes": len(boxes),
        "boxes_clipped_in_extension": clipped, "full_boxes_closed": 0,
        "added_volume_fraction": added / total_area, "full_guard_volume_fraction": full_guard / total_area,
        "pinch_i_minus_cut_cap": F(2, 47) - I,
        "guard_comparison_witness_in_checkpoint_relaxation": witness,
    }


def upper_bound(name, value, hypotheses=HYPOTHESES):
    return Bound(name, TOPIC, "upper", "min", (Affine(value, (F(0),)),), hypotheses)


def predecessors(incumbent):
    return (
        upper_bound("certified-incumbent-on-b3-comparison-band", incumbent),
        upper_bound("archived-b02-compact-cut-guard-on-b3-band", F(2449, 100000)),
        upper_bound("archived-two-reference-02480-on-b3-band", F(31, 1250)),
    )


def proposal():
    candidate = upper_bound(NAME, T)
    semantic = SemanticClaim(Scope.RESTRICTED, LedgerScope.RESTRICTED, 39, tuple(sorted(HYPOTHESES)))
    domain = Domain(("i",), ((I0, I),), strict=(Affine(-I0, (F(1),)),))
    return candidate, semantic, domain


def checks():
    if not __debug__:
        raise ValueError("The rational audit requires assertions.")
    assert sha256((HERE / "audit.md").read_bytes()).hexdigest() == EVIDENCE["audit_sha256"]
    assert all(sha256((PROJECT / name).read_bytes()).hexdigest() == digest
               for name, digest in SOURCES.items())
    return {
        "arithmetic": full_guard_checks(), "proof_profiles": profile_controls(),
        "prior_guards": historical_guard(), "checkpoint": checkpoint_comparison(),
    }


def verify_discovery(candidate, semantic, domain, certificate):
    if (candidate, semantic, domain) != proposal() or certificate != EVIDENCE:
        return {"verified": False, "code": "b03-certificate-scope-mismatch"}
    try:
        audit = checks()
    except (AssertionError, KeyError, OSError, ValueError):
        return {"verified": False, "code": "b03-independent-check-failed"}
    return {
        "verified": True, "code": "b03-independent-exact-low-cut-guard",
        "strict_extension": EVIDENCE["scope"], "full_guard": EVIDENCE["full_guard"],
        "minimum_contradiction_gap": str(audit["arithmetic"]["minimum_contradiction_gap"]),
        "added_volume_fraction": str(audit["checkpoint"]["added_volume_fraction"]),
    }


if __name__ == "__main__":
    from dataclasses import replace

    evidence = checks()
    candidate, semantic, domain = proposal()
    assert not domain.contains((I0,)) and domain.contains((I,))
    invalid = (
        (candidate, semantic, replace(domain, strict=()), EVIDENCE),
        (candidate, replace(semantic, impact=71), domain, EVIDENCE),
        (upper_bound(NAME, F(1, 50)), semantic, domain, EVIDENCE),
        (candidate, semantic, domain, {**EVIDENCE, "full_guard": "universal beta < 489/20000"}),
    )
    assert all(not verify_discovery(*submission)["verified"] for submission in invalid)
    print(json.dumps({**evidence, "scope_mutations_rejected": len(invalid)}, indent=2, default=str))
