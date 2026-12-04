"""Independent B05 geometry and clipping replay with pinned interval consumers."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
ARCHIVE = LAB.parent / ".aporithm" / "research" / "COTA_GLOBAL_0249"
SOURCE = ARCHIVE / "cobertura_momentos_02450.json"
DIGEST = "abec25edf3581f4887f3098cde36fd16aee854d9eb3c649bb99bd7d935f1d15f"
T, CAP, FLOOR = F(489, 20000), F(2, 47), F(411, 10000)
H, K = F(1, 2), 4 * T
BAND = ((F(1, 3), F(3, 8)), (F(0), F(1)), (F(1, 25), CAP), (F(0), F(1)))
ACTIVE = (BAND[0], BAND[1], (FLOOR, CAP), BAND[3])
SHIFTS = (F(0), F(1, 100), F(1, 50), F(3, 100), F(1, 25))


def psi(x):
    return (48 * x * x - 40 * x + 9) / 32


def right_gap_coefficients():
    right = F(23, 50)
    a, b, c = K + H, -2 * K - F(1, 4), 5 * T - CAP
    result = a * right**2 + b * right + c, 2 * a * right + b, a
    assert all(v > 0 for v in result)
    assert T > F(9, 376) and psi(F(3, 8)) == F(3, 128) < T
    return [str(v) for v in result]


def bisect(box, axis):
    assert type(axis) is int and 0 <= axis < 4
    lo, hi = box[axis]
    mid = (lo + hi) / 2
    return (box[:axis] + ((lo, mid),) + box[axis + 1:],
            box[:axis] + ((mid, hi),) + box[axis + 1:])


def lower_leaves(events):
    # Preorder visits the right geometric child first. The archive visits the
    # upper x root before the lower x root. Read only arities in the first root.
    balance = 1
    for position, event in enumerate(events, 1):
        balance += 1 if "split" in event else -1
        if balance == 0:
            break
    else:
        raise AssertionError("Upper root does not terminate")

    def walk(box, depth):
        index, event = next(rest)
        if "split" not in event:
            yield index, box, event
            return
        assert len(event) == 1 and depth < 66
        left, right = bisect(box, event["split"])
        yield from walk(right, depth + 1)
        yield from walk(left, depth + 1)

    rest = iter(enumerate(events[position:], position + 1))
    leaves = list(walk(BAND, 0))
    assert next(rest, None) is None
    return position, leaves


def pure_clip(x, z):
    lo, hi = x
    cap = T / (lo * (1 - lo))
    for eta in SHIFTS:
        # 4(1+K)A(mu,eta) = a mu^2 + b mu + c.
        a = -12 - 16 * K
        b = 4 + 12 * K - (4 + 8 * K) * eta
        c = eta**2 + 4 * K * eta - 4 * K
        assert a < 0
        if 2 * a * cap + b <= 0 or (a * cap + b) * cap + c >= 0:
            continue
        epsilon = eta**2 / (8 * K) + F(1, 10**7) if eta else F(0)
        if eta:
            assert 0 < epsilon < eta < K and (eta - epsilon)**2 < 8 * K * epsilon
        y, delta = 1 - hi, H - hi
        factor = K * delta - epsilon * y
        if factor <= 0:
            break
        assert epsilon < K and F(3, 2) - K > 0
        upper_width = max(CAP - T + psi(v) - K * (1 - v)**2 for v in x)
        if upper_width <= 0:
            return None, "nonpositive_width", eta
        lower = y * delta * factor / (hi * upper_width)
        if lower > z[1]:
            return None, "above_zeta_upper", eta
        new = (max(lower, z[0]), z[1])
        return new, "raised" if new != z else "same", eta
    return z, "inactive", None


def play(leaves, archive, use_clip):
    seen = Counter()
    shifts = Counter()
    resolved = Counter()
    inherited = Counter()
    open_events, repairs, duals = [], {}, []

    def evaluate(box, event, index):
        intersections = tuple((max(a, c), min(b, d)) for (a, b), (c, d) in zip(box, ACTIVE))
        if any(lo > hi for lo, hi in intersections):
            return "outside_active_band"
        bx, bz, bi, bl = intersections
        if use_clip:
            bz, state, eta = pure_clip(bx, bz)
            seen[state] += 1
            shifts[str(eta)] += 1
            if bz is None:
                return "shifted_pure_degree"
        x, z, i, density = [archive.Box(*axis) for axis in (bx, bz, bi, bl)]

        def ordinary(cost, cross):
            return archive.old.sign(x, z, T, True, cost[1], cost[0], *cross)

        verdict = ordinary(bi, bl)
        if verdict:
            return "original:" + verdict
        # Centered auxiliaries are derived only for the upper x root.
        assert not event.get("centered", False) and not event.get("fast", False)
        assert type(event.get("upper_price", False)) is bool
        data = archive.price_data(T, x, z, i, density, event.get("upper_price", False), False)
        if archive.direct_test(data):
            return "direct"
        if event["why"] == "momentos_conjuntos":
            ceilings = [F(v) for v in event["ceilings"]]
            rows = [[F(v) for v in row] for row in event["coefficients"]]
            assert len(ceilings) == len(rows) == 2 and all(v >= 0 for v in ceilings)
            assert all(len(row) == 5 for row in rows)
            if all(archive.prove(data, row, kind, limit, 15)[0]
                   for row, kind, limit in zip(rows, ("J", "B"), ceilings, strict=True)):
                if archive.physical_test(data, *ceilings, 96):
                    duals.append(index)
                    return "moment_dual"
        if bl == (0, 1) and archive.refinement.interior(x, z, T, True, *bi, 1):
            return "one_cost_split"
        return None

    def repair(box, event, index, depth=0):
        result = evaluate(box, event, index)
        if result:
            return [(depth, result)]
        if depth == 4:
            return None
        weights = (24, 1, 20, F(1, 8))
        axis = max(range(4), key=lambda j: (box[j][1] - box[j][0]) * weights[j])
        left, right = bisect(box, axis)
        first = repair(left, event, index, depth + 1)
        if first is None:
            return None
        second = repair(right, event, index, depth + 1)
        return first + second if second is not None else None

    for index, box, event in leaves:
        inherited[event["why"]] += 1
        receipt = repair(box, event, index)
        if receipt is None:
            open_events.append(index)
            continue
        if len(receipt) > 1:
            repairs[index] = receipt
        resolved["bounded_repair" if len(receipt) > 1 else receipt[0][1]] += 1
    return {"original_leaf_counts": resolved, "inherited_reasons": inherited,
            "clipping_calls": seen, "shift_counts": shifts, "open_events": open_events,
            "repair_terminal_reasons_by_event": repairs, "used_dual_events": duals}


def check_zeta_equality(leaves):
    for index, (x, *_), _ in leaves:
        clipped, state, eta = pure_clip(x, (F(0), F(1)))
        if state != "raised" or not eta:
            continue
        threshold = clipped[0]
        assert 0 < threshold <= 1
        point = (threshold, threshold)
        assert pure_clip(x, point)[0] == point
        below = threshold / 2
        assert pure_clip(x, (F(0), below))[0] is None
        return {"event_x_axis": index, "threshold": str(threshold), "positive_shift": str(eta)}
    raise AssertionError("No active positive shift suitable for the endpoint control")


def main():
    original = (HERE / "exterior_certificate.json").read_bytes()
    assert sha256(original).hexdigest() == "cf14d6c351395c926e49aa3733e36dcd8e5b6c1c43de4705a42babeb82bc0ea5"
    expected = json.loads(original)
    for name, digest in expected["archived_readers_sha256"].items():
        assert sha256((ARCHIVE / name).read_bytes()).hexdigest() == digest
    sys.path.insert(0, str(ARCHIVE))
    import verificar_momentos_conjuntos as archived

    raw = SOURCE.read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    certificate = json.loads(raw)
    assert F(certificate["umbral"]) == F(49, 2000) > T
    archived.old.guards(T)
    events = certificate["events"]
    upper_count, leaves = lower_leaves(events)
    assert upper_count == 197771 and len(events) - upper_count == 377 and len(leaves) == 189
    clipped = play(leaves, archived, True)
    assert not clipped["open_events"] and clipped["original_leaf_counts"] == expected["lower_root"]["counts"]
    assert not clipped["used_dual_events"]
    unclipped = play(leaves, archived, False)
    assert len(unclipped["open_events"]) == 3 and unclipped["open_events"][0] == 197799
    print(json.dumps({"target": str(T), "active_root_box": [[str(v) for v in a] for a in ACTIVE],
                      "right_gap_constant_linear_quadratic": right_gap_coefficients(),
                      "lower_events": len(events) - upper_count, "geometry_only_prefix_events": upper_count,
                      "zeta_endpoint_control": check_zeta_equality(leaves),
                      "with_clipping": clipped, "without_clipping": unclipped}, indent=2))


if __name__ == "__main__":
    main()
