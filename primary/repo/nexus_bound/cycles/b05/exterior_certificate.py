"""Check the B05 exterior-mass proposal against its exact evidence."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import sys

from nexus.leverage import Gate, Scope


HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
ARCHIVE = LAB.parent / ".aporithm/research"
BRANCH = "b05-high-cut-exterior-mass"
PARADIGM = "bcl-exterior-mass-with-shifted-pure-moment"
FAMILY = "bcl-minimum-cut-upper-root-joint-moments"
HIGH_KEY = "792e99f43069a4fd79a2cd5d31cfad1540a0680ea08773a3632216c1adf87118"
CLAIM = (
    "For every finite simple triangle-free graph with normalized nonnegative real capacities "
    "and minimum interior cut energy i > 411/10000, if some minimum cut has smaller side "
    "of mass x <= 3/8 or x >= 23/50, then beta < 489/20000."
)
HYPOTHESES = (
    "finite-simple-triangle-free-graph", "normalized-nonnegative-capacities", "same-optimal-cut",
)
BRIDGE = (
    "At the same target and on the same high-cut obligation, retain only 3/8 < x < 23/50. "
    "The remaining interior coverage and a licensed union are still required."
)
TARGET, FLOOR, CAP = F(489, 20000), F(411, 10000), F(2, 47)
HALF, LEFT, RIGHT = F(1, 2), F(3, 8), F(23, 50)
RECEIPT = "cycles/b05/exterior_certificate.json"
RECEIPT_SHA = "cf14d6c351395c926e49aa3733e36dcd8e5b6c1c43de4705a42babeb82bc0ea5"
SOURCE = "cycles/b05/strategy.md"
REPLAY_SHA = "21451838eeb69d6c5844f6d14db81fb9e3ec3dfedfed591f0d047401c127a35e"
PROVISIONAL = "COMPLETADO_02445_20261121/cert_02445_root0.json"
PROVISIONAL_SHA = "f67971aeaa4c2a591da64b2aa850fabf61830908954cf149890d84b224653d0b"
LOW_CUT = "cycles/b03/certify_receipt_formalizer.json"
LOW_CUT_SHA = "57f0e7adefef656da380ce1628b05e5e9947953e1582bdd756544e6d193c9737"
READERS = {
    "verificar_momentos_conjuntos.py": "947aee7c701afdc39baf915bf5ca74ba76182ab74dd677df2a4d723167896de2",
    "verificar_minimo_comun.py": "0593d2b98355f89730e7b6c2aad113c3412451f03999fd26671f05af13277d71",
    "refinar_coste_y_cruce.py": "8d4a32d36230a70606e47c1b7b9463336284b8457431d2e7bd69fb787cb04b2c",
    "momentos_conjuntos.py": "c7d453f0244af490cf5f0ae9e91d5fe3bda20fc0ec3708ca7bb9c6e994f3a9f8",
    "duales_polinomicos.py": "807b5ce4b216357c21a2d41f20a81e8b72d9469acc1802b47f9acb598e527837",
    "intervalos_centrados.py": "4b608591ff50212bb7ed8b780e5c6e8ff25a63bbd895288d6c8bb0004d06ec6c",
    "CERTIFICADO_024889/momentos_de_precio_y_cuota.py": "4b6439b1a6aa6a8f6fe4a425bcfb9f76b9525cbe2e254c157c2e70a8b9faa2fc",
}


def checked_bytes(path, expected):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != expected:
        raise ValueError(f"Source hash mismatch: {path.name}")
    return raw


def parameters():
    return {
        "edge_count": "unordered-once", "mass_quota": "1/2",
        "target": str(TARGET), "strict_cut_floor": str(FLOOR),
        "exterior": ["x <= 3/8", "x >= 23/50"], "source": SOURCE,
        "certificate": RECEIPT, "certificate_sha256": RECEIPT_SHA,
    }


def exact_guards():
    left_gap = TARGET - F(9, 16) * CAP
    right_gap = 4 * TARGET * (1 - RIGHT)**2 + TARGET - CAP - RIGHT * (HALF - RIGHT) / 2
    right_slope = -8 * TARGET * (1 - RIGHT) + RIGHT - F(1, 4)
    right_curvature = 8 * TARGET + 1
    join_left = F(3, 2) * LEFT**2 - F(5, 4) * LEFT + F(9, 32)
    join_right = LEFT * (HALF - LEFT) / 2
    assert left_gap > 0 and right_gap > 0 and right_slope > 0 and right_curvature > 0
    assert join_left == join_right == F(3, 128) < TARGET and CAP / 2 < TARGET
    assert F(1, 25) < FLOOR < CAP
    k = 4 * TARGET
    assert 2 / (1 + k) - 8 < 0
    epsilons = []
    for eta in (F(1, 100), F(1, 50), F(3, 100), F(1, 25)):
        eps = eta**2 / (32 * TARGET) + F(1, 10**7)
        assert 0 < eps < eta < k
        assert (eta - eps)**2 / 4 < 8 * TARGET * eps
        epsilons.append([str(eta), str(eps), str(8 * TARGET * eps - (eta - eps)**2 / 4)])
    return {
        "left_gap": str(left_gap), "right_gap_at_23_over_50": str(right_gap),
        "right_slope_at_23_over_50": str(right_slope), "right_curvature": str(right_curvature),
        "psi_at_3_over_8": str(join_left), "shifted_moment_constants": epsilons,
    }


def certificate():
    guards = exact_guards()
    checked_bytes(HERE / "replay_lower_root.py", REPLAY_SHA)
    for name, digest in READERS.items():
        checked_bytes(ARCHIVE / "COTA_GLOBAL_0249" / name, digest)
    from . import replay_lower_root

    low_cut = json.loads(checked_bytes(LAB / LOW_CUT, LOW_CUT_SHA))
    assert low_cut["verified"] and low_cut["verification"]["verified"]
    assert low_cut["verification"]["conclusion"] == "beta(G,w) < 489/20000"
    assert low_cut["verification"]["arithmetic"]["cut_cap"] == str(FLOOR)
    historical = json.loads(checked_bytes(ARCHIVE / PROVISIONAL, PROVISIONAL_SHA))
    assert historical["T"] == str(TARGET) and historical["complete"] and historical["pending"] == 0
    full_box = [["1/3", "3/8"], ["0", "1"], ["1/25", "2/47"], ["0", "1"]]
    assert historical["root"] == full_box
    assert historical["leaves"] == 5770 and historical["nodes"] == len(historical["events"]) == 11539
    lower_root, depth = replay_lower_root.archived.initial_boxes()[0]
    assert [[str(bound) for bound in axis] for axis in lower_root] == full_box and depth == 0

    replay = replay_lower_root.verify(TARGET)
    assert replay.pop("seconds") < 17
    assert replay["status"] == "covered" and not replay["first_open"]
    assert replay["lower_events"] == 377 and sum(replay["counts"].values()) == 189
    return {
        "target": str(TARGET), "strict_cut_floor": str(FLOOR),
        "included_mass_intervals": [["0", "3/8"], ["23/50", "1/2"]],
        "exact_guards": guards,
        "lower_root": {"box": full_box, "replay_sha256": REPLAY_SHA, **replay},
        "archived_readers_sha256": READERS,
        "b03_receipt_sha256": LOW_CUT_SHA,
        "historical_producer_artifact": {
            "sha256": PROVISIONAL_SHA, "leaves": historical["leaves"],
            "scope": "reference only; no replay of the provisional leaf claims",
        },
    }


def check_campaign(proposal):
    try:
        matches = (
            proposal.branch == BRANCH and proposal.paradigm == PARADIGM
            and proposal.claim == CLAIM and proposal.bridge == BRIDGE
            and proposal.scope == Scope.UNIVERSAL and proposal.purpose == "reduction"
            and proposal.version == 1 and proposal.phase == "open"
            and proposal.domain == "erdos128-bound" and proposal.family == FAMILY
            and proposal.obligation_key == HIGH_KEY and proposal.analytic_channel == "independent"
            and frozenset(proposal.hypotheses) == frozenset(HYPOTHESES)
            and proposal.parameters == parameters()
        )
        if matches and json.loads(checked_bytes(LAB / RECEIPT, RECEIPT_SHA)) == certificate():
            return Gate(True, "Exact arithmetic reproduces the B05 exterior-mass proposal.",
                        code="b05_exterior_mass_verified")
    except (OSError, ValueError, AssertionError, ArithmeticError) as error:
        return Gate(False, f"Exterior-mass evidence did not reproduce: {error}",
                    code="b05_exterior_mass_unverified")
    return Gate(False, "The proposed scope and receipt must match B05 exterior-mass evidence.",
                code="b05_exterior_mass_unverified")


if __name__ == "__main__":
    sys.path.insert(0, str(LAB))
    from cycles.b05.exterior_certificate import certificate as generate

    print(json.dumps(generate(), indent=2))
