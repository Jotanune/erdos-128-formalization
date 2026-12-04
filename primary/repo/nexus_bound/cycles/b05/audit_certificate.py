"""Audit B05 using independently reconstructed rational boxes and pinned readers."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import sys

from nexus.dominance import Affine, Bound, Domain
from nexus.leverage import Scope
from nexus.semantic import LedgerScope, SemanticClaim


HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
PROJECT = LAB.parent
ARCHIVE = PROJECT / ".aporithm/research"
READERS = ARCHIVE / "COTA_GLOBAL_0249"
BASE, TARGET, TIGHTER = F(49, 2000), F(489, 20000), F(488999, 20000000)
FLOOR, CAP = F(411, 10000), F(2, 47)
THIRD, JOIN, RIGHT, HALF = F(1, 3), F(3, 8), F(23, 50), F(1, 2)
ROOT = ((THIRD, JOIN), (F(0), F(1)), (F(1, 25), CAP), (F(0), F(1)))
SOURCE = "cobertura_momentos_02450.json"
SOURCE_SHA = "abec25edf3581f4887f3098cde36fd16aee854d9eb3c649bb99bd7d935f1d15f"
HISTORICAL = "COMPLETADO_02445_20261121/cert_02445_root0.json"
HISTORICAL_SHA = "f67971aeaa4c2a591da64b2aa850fabf61830908954cf149890d84b224653d0b"
BRIEF = "a3f310ee051e24742103b7fcf47956ea2f7921e8a050d33e91f53b5332d9f1a4"
TOPIC = "weighted-half-energy-in-b05-lower-root-high-cut"
NAME = "b05-shifted-pure-moment-lower-root"
STRIP = ((F(749, 2000), F(1499, 4000)), (F(9, 16), F(11, 16)),
         (F(21, 500), F(17, 400)), (F(47, 100), F(12, 25)), (F(73, 200), F(11, 30)))
HYPOTHESES = frozenset((
    "finite-simple-triangle-free-graph", "normalized-nonnegative-capacities", "same-optimal-cut",
))
BCL = "Balogh–Clemen–Lidický, Max Cuts in Triangle-free Graphs, arXiv:2103.14179v1, Theorem 1.2(a,b)"
EVIDENCE = {
    "kind": "b05-audited-shifted-pure-moment",
    "audit": "cycles/b05/audit.md",
    "audit_sha256": "d4d3bed3702a3c66e7ed8695bcfe3529320c02928b9eeabef13dfd3ae631874a",
    "arithmetic": "cycles/b05/audit_certificate.py",
    "external": [BCL],
    "historical_producer_sha256": HISTORICAL_SHA,
    "scope": "The submitted high-cut strip lies in lower-root leaf 197799, with zeta at 489/20000.",
    "conclusion": "beta < 488999/20000000 on the submitted strip",
    "winner_at_489_over_20000": "i > 411/10000 and selected minimum cut x <= 3/8 or x >= 23/50",
    "tighter_replay_scope": "i in [411/10000,2/47] and selected minimum cut x in [1/3,3/8]",
    "global_coverage": 0,
}
SOURCES = {
    "nexus_bound/cycles/b05/strategy.md": "4da87414fada1bf236d2372106c69562ae6604e6c2c5457fc91d5f97bc5cd2dd",
    "nexus_bound/cycles/b05/adversary.md": "a06780cd4160cd88785f76142d9f51edc37c146df80180aa43503a8d4a1211de",
    "nexus_bound/cycles/b05/exterior_certificate.py": "b233a2cb8b19a8251de32b8580954dc3bb3237d6451a1c4688376ea3b3900865",
    "nexus_bound/cycles/b05/exterior_certificate.json": "cf14d6c351395c926e49aa3733e36dcd8e5b6c1c43de4705a42babeb82bc0ea5",
    "nexus_bound/cycles/b05/replay_lower_root.py": "21451838eeb69d6c5844f6d14db81fb9e3ec3dfedfed591f0d047401c127a35e",
    "nexus_bound/cycles/b05/adversary_replay.py": "32d4e3bfd8d7c55770be8c811918e9b9ee0cc6a19d1535792583e2dca0a037cc",
    "nexus_bound/cycles/b05/checks_adversary.json": "3408d5d38e3b754f66460df79eba2ade2d90618493191faa33287f0c8485cf4d",
    "nexus_bound/cycles/b05/handoff_adversary.json": "1a44f8b1bd292573fc91993327b4184a8e99073a84f455905a1e1f851277df7e",
    "nexus_bound/cycles/b03/certify_receipt_formalizer.json":
        "57f0e7adefef656da380ce1628b05e5e9947953e1582bdd756544e6d193c9737",
    "nexus_bound/PINCH_POINT_AUDIT.md": "476b23398dbc188dc2014c21bc6bfa466b4ee8a4387d33ee64ec40feeea5e039",
    "nexus_bound/cycles/b02/compact_cut_guard.md": "3da21d36c6bc31568b342dbca758f5a2eeac731e30e9ddee7dfcec576f3066cf",
    ".aporithm/research/PAPER_FORMALIZACION_ERDOS128/proof_audit/MAPA_COMPLETO_DE_LA_PRUEBA.md":
        "d9a02174d415d1a7caf7873550c634852a15929d38d139d7c925ecdd7a70d391",
    ".aporithm/research/VALIDACION_NUCLEO_02450_20261121/PAQUETE_REVISION_PRIVADA_02450.md":
        "4686f6b9f50997e454a1b1650dbf8c04ea96e72b27cbee57dbdd2565cc280600",
    ".aporithm/research/EMISION_02445_20261121/ACTA_CIERRE.md":
        "f782696f693d68b9916c472c070940b63804e50c1ed10d2c170957fa1dffb70c",
}
ARCHIVE_READERS = {
    "verificar_minimo_comun.py": "0593d2b98355f89730e7b6c2aad113c3412451f03999fd26671f05af13277d71",
    "refinar_coste_y_cruce.py": "8d4a32d36230a70606e47c1b7b9463336284b8457431d2e7bd69fb787cb04b2c",
    "momentos_conjuntos.py": "c7d453f0244af490cf5f0ae9e91d5fe3bda20fc0ec3708ca7bb9c6e994f3a9f8",
    "CERTIFICADO_024889/momentos_de_precio_y_cuota.py":
        "4b6439b1a6aa6a8f6fe4a425bcfb9f76b9525cbe2e254c157c2e70a8b9faa2fc",
}


def checked_bytes(file, digest):
    raw = file.read_bytes()
    assert sha256(raw).hexdigest() == digest, file
    return raw


def psi(x):
    return F(3, 2) * x*x - F(5, 4) * x + F(9, 32)


def exterior_gaps(T):
    y = 1 - RIGHT
    right_gap = 4*T*y*y + T - CAP - RIGHT*(HALF-RIGHT)/2
    right_slope = RIGHT-F(1, 4)-8*T*y
    right_second_derivative = 1 + 8*T
    left_gap = T-F(9, 16)*CAP
    assert T > F(3, 125) > F(3, 128) and T < F(1, 32)
    assert min(left_gap, right_gap, right_slope, right_second_derivative) > 0
    assert psi(JOIN) == JOIN*(HALF-JOIN)/2 == F(3, 128)
    return left_gap, right_gap, right_slope, right_second_derivative


def clip(x, z, T):
    k = 4*T
    a, b = x
    m = T/(a*(1-a))
    for shift_steps in range(5):
        eta = F(shift_steps, 100)
        # Coefficients of (1+k) times the maximum of the lower-degree quadratic.
        c2 = -(3+4*k)
        c1 = 1+3*k-(1+2*k)*eta
        c0 = -k+k*eta+eta*eta/4
        if c2*m*m+c1*m+c0 >= 0 or 2*c2*m+c1 <= 0:
            continue
        eps = eta*eta/(8*k)+F(1, 10**7) if eta else F(0)
        if eta:
            assert 0 < eps < eta < k and (eta-eps)**2 < 8*k*eps
        tail = k*(HALF-b)-eps*(1-b)
        if tail <= 0:
            return z
        assert F(3, 2)-k > 0 and eps < k
        width = max(CAP+psi(v)-T-k*(1-v)**2 for v in x)
        if width <= 0:
            return None
        z_min = (1-b)*(HALF-b)*tail/(b*width)
        return None if z_min > z[1] else (max(z_min, z[0]), z[1])
    return z


def cut(box, axis):
    assert type(axis) is int and 0 <= axis < 4
    a, b = box[axis]
    m = (a+b)/2
    return tuple(box[:axis] + (side,) + box[axis+1:] for side in ((a, m), (m, b)))


def geometry(events):
    # Delimit the first preorder tree by arity, then only consume x <= 3/8.
    slots = 1
    for skip, event in enumerate(events, 1):
        slots += 1 if "split" in event else -1
        if slots == 0:
            break
    assert slots == 0 and skip == 197771
    stack = [(ROOT, 0)]
    leaves = []
    for index, event in enumerate(events[skip:], skip+1):
        box, depth = stack.pop()
        if "split" in event:
            assert set(event) == {"split"} and depth < 66
            stack.extend((child, depth+1) for child in cut(box, event["split"]))
        else:
            assert not event.get("centered", False) and not event.get("fast", False)
            assert type(event.get("upper_price", False)) is bool
            assert event["why"] != "momentos_conjuntos"
            leaves.append((index, box, event.get("upper_price", False)))
    assert not stack and len(events)-skip == 377 and len(leaves) == 189
    return leaves


def terminal(T, box, upper_price, use_clip, readers):
    old, direct, refinement = readers
    x, z, i, L = box
    if i[1] < FLOOR:
        return "outside_active_cut_band"
    i = (max(i[0], FLOOR), i[1])
    if use_clip:
        z = clip(x, z, T)
        if z is None:
            return "shifted_pure_degree"
    X, Z, D = (old.Box(*axis) for axis in (x, z, L))
    previous = old.sign(X, Z, T, True, i[1], i[0], *L)
    if previous is not None:
        return "original:" + previous
    # Retain the actual cost interval for physical_test even under a weaker price.
    data = direct.parameters(T, X, Z, old.Box(i[1]) if upper_price else old.Box(*i), D)
    data["i"] = old.Box(*i)
    if direct.direct_test(data) is not None:
        return "direct"
    if L == (0, 1) and refinement.interior(X, Z, T, True, *i, 1):
        return "one_cost_split"
    return None


def cover(T, leaves, readers, *, use_clip=True):
    old, direct, _ = readers
    old.guards(T)
    alpha = direct.alpha_cap(T)
    assert THIRD <= alpha < JOIN and psi(alpha) < T

    def prove(box, upper_price, depth):
        reason = terminal(T, box, upper_price, use_clip, readers)
        if reason is not None:
            return ((depth, reason),)
        if depth == 4:
            return ()
        widths = tuple((b-a)*weight for (a, b), weight in zip(box, (24, 1, 20, F(1, 8))))
        lower, upper = cut(box, widths.index(max(widths)))
        proof_lower = prove(lower, upper_price, depth+1)
        proof_upper = prove(upper, upper_price, depth+1) if proof_lower else ()
        return proof_lower + proof_upper if proof_upper else ()

    counts, gaps, repairs = Counter(), {}, {}
    for index, box, upper_price in leaves:
        verdict = prove(box, upper_price, 0)
        if not verdict:
            gaps[index] = box
            continue
        counts["bounded_repair" if len(verdict) > 1 else verdict[0][1]] += 1
        if len(verdict) > 1:
            repairs[index] = verdict
    return {"counts": dict(counts), "open": gaps, "repairs": repairs, "independence_cap": alpha}


def open_readers():
    for relative, digest in ARCHIVE_READERS.items():
        checked_bytes(READERS / relative, digest)
    sys.path.insert(0, str(READERS))
    import verificar_minimo_comun as old
    import momentos_conjuntos as direct
    import refinar_coste_y_cruce as refinement

    for module in (old, direct, refinement):
        assert Path(module.__file__).resolve() == READERS / (module.__name__ + ".py")
    assert old.LEVELS[0] == 0 and old.LEVELS[-1] == 1
    assert all(a < b for a, b in zip(old.LEVELS, old.LEVELS[1:]))
    return old, direct, refinement


def check_coverage(*, controls=True):
    source = json.loads(checked_bytes(READERS / SOURCE, SOURCE_SHA))
    assert F(source["umbral"]) == BASE
    leaves, readers = geometry(source["events"]), open_readers()
    original, tighter = (cover(T, leaves, readers) for T in (TARGET, TIGHTER))
    assert all(not row["open"] and sum(row["counts"].values()) == 189 for row in (original, tighter))
    result = {"target_replay": original, "tighter_replay": tighter,
              "target_exterior_margins": exterior_gaps(TARGET), "root_events": 377}
    if controls:
        control = cover(TARGET, leaves, readers, use_clip=False)
        assert set(control["open"]) == {197799, 197820, 197844}
        assert set(original["repairs"]) == {198118, 198121, 198127, 198139}
        assert original["counts"] == json.loads((HERE / "checks_adversary.json").read_bytes())[
            "with_clipping"]["original_leaf_counts"]
        rational_x = next(box[0] for index, box, _ in leaves if index == 197782)
        boundary = F(269015450624, 354964315155)
        assert clip(rational_x, (boundary, boundary), TARGET) == (boundary, boundary)
        assert clip(rational_x, (F(0), boundary/2), TARGET) is None
        result["control_without_clipping"] = control
    return result


def upper(name, value, *additional_hypotheses):
    return Bound(name, TOPIC, "upper", "min", (Affine(value, (F(0),)*len(STRIP)),),
                 HYPOTHESES.union(additional_hypotheses))


def predecessors():
    # ROOT[0] is included as a comparator at its stated threshold even without
    # a prior independent receipt. Guards requiring another regime stay visible.
    return (
        upper("accepted-universal-49-over-2000", BASE),
        upper("archived-02445-root0-producer-conservative-comparator", TARGET),
        upper("b03-certified-low-cut", TARGET, "i<=411/10000"),
        upper("b02-compact-cut-guard", F(2449, 100000), "i<=103/2500"),
        upper("archived-low-cut-energy", F(3, 125), "i<=1/25"),
        upper("archived-density-low-plus-low-cut", F(3, 125), "rho<1243/5000"),
        upper("archived-density-high-plus-low-cut", F(3, 125), "rho>3197/10000"),
        upper("archived-proportional-low-density", F(3, 125), "rho<=24/125"),
        upper("archived-theorem-36-1", F(1, 50), "rho<=383/2000"),
        upper("archived-left-mass-proportional", F(9, 376), "x<=1/3"),
        upper("archived-right-mass-envelope", F(6081, 254552), "x>=23/50"),
        upper("archived-balanced-endpoint", F(1, 47), "x=1/2"),
        upper("archived-alpha-baseline", F(4897787, 200000000), "alpha>=3673/10000"),
        upper("archived-alpha-first-step", F(152779, 6250000), "alpha>=919/2500"),
        upper("archived-alpha-three-eighths", F(3, 128), "alpha>=3/8"),
        upper("archived-v6-1221-over-50000", F(1221, 50000), "x>=4109/10000-in-v6-box"),
    )


def proposal():
    return (
        upper(NAME, TIGHTER),
        SemanticClaim(Scope.RESTRICTED, LedgerScope.EXTERNAL, 1, tuple(sorted(HYPOTHESES)), (BCL,)),
        Domain(("x", "zeta_at_489_over_20000", "i", "L", "alpha"), STRIP),
    )


def comparison():
    root = json.loads(checked_bytes(ARCHIVE / HISTORICAL, HISTORICAL_SHA))
    assert F(root["T"]) == TARGET and root["pending"] == 0 and root["complete"]
    assert tuple(tuple(map(F, axis)) for axis in root["root"]) == ROOT
    assert root["leaves"] == 5770 and root["nodes"] == len(root["events"]) == 11539
    prior = json.loads((LAB / "cycles/b03/certify_receipt_formalizer.json").read_bytes())
    assert prior["verified"] and prior["verification"]["verified"]
    assert F(prior["verification"]["arithmetic"]["cut_cap"]) == FLOOR
    assert prior["verification"]["conclusion"] == "beta(G,w) < 489/20000"
    x, z, i, L, alpha = STRIP
    assert THIRD < x[0] and x[1] < JOIN < F(4109, 10000) < RIGHT
    assert F(1, 25) < FLOOR < F(103, 2500) < i[0] < i[1] < CAP
    assert alpha[1] < F(3673, 10000) < F(919, 2500) < JOIN
    rho_min = 2*(i[0]+x[0]*(1-x[0])*L[0])
    rho_max = 2*(i[1]+x[1]*(1-x[1])*L[1])
    assert F(383, 2000) < F(24, 125) < F(1243, 5000) < rho_min < rho_max < F(3197, 10000)
    assert TARGET - TIGHTER == F(1, 20000000) and BASE - TIGHTER == F(1001, 20000000)
    assert clip(x, z, TARGET) is None

    midpoint = tuple((lo+hi)/2 for lo, hi in STRIP)
    assert proposal()[2].contains(midpoint)
    m, zz, ii, cross, aa = midpoint
    y = 1-m
    j0, j1 = 4*TARGET*y*y, min(CAP, CAP+psi(m)-TARGET)
    assert 0 < j0 < j1
    j = j0 + zz*(j1-j0)
    assert j0 < j < j1 and 0 < ii-j < m*m/4 and j < y*y/4
    assert TARGET < min(j/(4*y*y), ii-j+psi(m), psi(aa))
    rho = 2*(ii+m*y*cross)
    assert rho_min < rho < rho_max and rho < aa
    return {"regional_strip": STRIP, "density_range": (rho_min, rho_max),
            "scalar_midpoint_only": {"x_zeta_i_L_alpha": midpoint, "j_at_target": j, "rho": rho},
            "historical_root0": {"threshold": TARGET, "leaves": root["leaves"],
                                 "status": "producer emission, prior independent receipt pending"},
            "gain_over_root0_threshold": TARGET-TIGHTER, "gain_over_accepted_base": BASE-TIGHTER}


def checks():
    if not __debug__:
        raise ValueError("The audit requires assertions.")
    checked_bytes(HERE / "audit.md", EVIDENCE["audit_sha256"])
    for relative, digest in SOURCES.items():
        checked_bytes(PROJECT / relative, digest)
    coverage = check_coverage()
    source_box = coverage["control_without_clipping"]["open"][197799]
    assert all(a <= lo < hi <= b for (a, b), (lo, hi) in zip(source_box, STRIP[:4]))
    return {"external": [BCL], "target": TARGET, "tighter_target": TIGHTER,
            "global_coverage": 0, "comparison": comparison(), **coverage}


def verify_discovery(candidate, semantic, domain, certificate):
    if (candidate, semantic, domain) != proposal() or certificate != EVIDENCE:
        return {"verified": False, "code": "b05-discovery-scope-mismatch"}
    try:
        audit = checks()
    except (AssertionError, ArithmeticError, ImportError, KeyError, OSError, ValueError):
        return {"verified": False, "code": "b05-independent-replay-failed"}
    return {"verified": True, "code": "b05-exact-high-cut-lower-root-strict-regional-bound",
            "regional_gain_over_root0_threshold": str(audit["comparison"]["gain_over_root0_threshold"]),
            "regional_gain_over_base": str(audit["comparison"]["gain_over_accepted_base"]),
            "checked_leaves_at_both_thresholds": 189, "external": [BCL], "global_coverage": 0}


if __name__ == "__main__":
    from dataclasses import replace

    evidence = checks()
    candidate, semantic, domain = proposal()
    ill_scoped = ((candidate, replace(semantic, external=()), domain, EVIDENCE),
                  (candidate, semantic, replace(domain, box=ROOT+STRIP[-1:]), EVIDENCE),
                  (upper(NAME, F(1, 50)), semantic, domain, EVIDENCE),
                  (candidate, semantic, domain, {**EVIDENCE, "global_coverage": 100}))
    assert all(not verify_discovery(*submission)["verified"] for submission in ill_scoped)
    print(json.dumps({**evidence, "scope_mutations_rejected": len(ill_scoped)}, indent=2, default=str))
