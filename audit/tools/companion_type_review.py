"""Reproduce the evidence links for the final bilingual companion scope review."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean_suite"
PAPERS = ROOT / "companions"
BLOCK = re.compile(
    r"\\begin\{(theorem|lemma|cor|prop)\}\\label\{([^}]+)\}(.*?)\\end\{\1\}", re.S
)

# Public labels followed by source declarations actually inspected. Supporting
# finite examples and stability inputs retain their own separately named entries.
MAP = {
    "c:four": "Cayley_Theorem.cayley_four Cayley_Theorem.cayley_published",
    "c:sign": "Cayley_Regular.spectral_equality Cayley_Bisection.bisection Cayley_Bisection.equitable",
    "c:mono": "Cayley_InducedBasis.monomial_basis Cayley_InducedBasis.induced_intertwines",
    "c:galois": "Cayley_RationalCriterion.rational_criterion",
    "c:octave": "Cayley_OctagonShore.shore_cost Cayley_Eight.fourier_modulus Cayley_Weights.low_frequency",
    "c:fibres": "Inertia_Fibres.cayley_pullback",
    "r:equality": "Rigidity_GraphonRepresentatives.unit_interval_equality_ae Rigidity_MeasurablePairs.isolated_remainder",
    "r:pairs": "Rigidity_KernelPairBounds.exterior_pair_bound",
    "r:scalar": "Rigidity_Scalar.scalar Rigidity_Scalar.balance_pair",
    "r:window": "Rigidity_GraphonSameWindow.same_independence_window",
    "r:defects": "Rigidity_Quotient.quotient_parameters Rigidity_ClebschDefects.finite_clebsch",
    "r:kernel": "Rigidity_KernelQuotient.zero_defect_quotient Rigidity_KernelDefectWindow.small_defect_window Rigidity_KernelDefectWindow.small_clebsch_defect",
    "i:inertia": "Inertia_Theorem.connected_model Inertia_Theorem.physical_bound",
    "i:schur": "Inertia_InducedSchur.induced_schur Inertia_Schur.equal_contacts Inertia_ContactHost.same_mask_rows",
    "i:balance": "Inertia_Balance.balance",
    "i:path": "Inertia_PairedShore.remaining_contains_path Inertia_Antineighborhood.antineighborhood_four",
    "i:width": "Inertia_Width.treewidth_five",
}
EXAMPLES = {
    "cayley_examples": "Model_Quaternion.exact_half Model_Wagner.exact_half Model_Clebsch.exact_half Model_Petersen.exact_half Model_PetersenSpectrum.strict_spectral_gap",
    "rigidity_examples": "Model_Pentagon.exact_half Model_Petersen.exact_half Rigidity_SharpDeletion.sharp_radius Rigidity_RotationCore.deletion_radius",
    "inertia_contact_and_petersen_checks": "Inertia_ContactHost.small_host_from_block Inertia_PetersenInterface.receipt_response Inertia_CoverExact.exact_cover",
}


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def proof(name: str, modules: dict) -> dict:
    module, decl = name.split(".")
    source = LEAN / (module + ".lean")
    olean = LEAN / (module + ".olean")
    receipt = LEAN / "receipts" / (module + ".json")
    r = json.loads(receipt.read_bytes())
    raw = source.read_bytes()
    if module not in modules:
        if digest(raw) != r["source"] or digest(olean.read_bytes()) != r["olean"]:
            raise ValueError(f"{module}: source or object differs from recorded compilation")
        if r["threads"] != 1 or "version 4.21.0," not in r["version"]:
            raise ValueError(f"{module}: incorrect Lean environment")
        modules[module] = {"source": r["source"], "olean": r["olean"], "receipt": digest(receipt.read_bytes())}
    text = raw.decode("utf-8-sig")
    declaration = re.search(r"^#print axioms ([\w.]+\." + decl + r")\s*$", text, re.M)
    if not declaration:
        raise ValueError(f"{name}: declaration absent")
    full = declaration[1]
    ax = next(line for line in r["output"].splitlines() if "'" + full + "'" in line)
    return {"declaration": full, "module": module, "print_axioms": ax}


def checked() -> dict:
    modules = {}
    articles = {}
    found = set()
    for folder in sorted(PAPERS.glob("companion_*")):
        versions = {}
        for lang in ("en", "es"):
            src, = (folder / lang).glob("*.tex")
            raw = src.read_bytes()
            blocks = {m[2]: digest(m[0].encode("utf-8")) for m in BLOCK.finditer(raw.decode("utf-8-sig"))}
            versions[lang] = {"file": src.relative_to(ROOT).as_posix(), "sha256": digest(raw), "statements": blocks}
        labels = list(versions["en"]["statements"])
        if labels != list(versions["es"]["statements"]):
            raise ValueError(f"{folder.name}: labels or order differ")
        articles[folder.name] = {"sources": versions, "evidence": {
            label: [proof(s, modules) for s in MAP[label].split()] for label in labels
        }}
        found.update(labels)
    if found != set(MAP):
        raise ValueError("Incomplete statement coverage")
    result = {
        "scope": "Focused human review of hypotheses, scope and typed inputs for the three bilingual companions. The script rechecks source identities, statement order and archived proof-object receipts. It does not mechanically translate LaTeX into Lean.",
        "articles": articles,
        "examples": {key: [proof(s, modules) for s in names.split()] for key,names in EXAMPLES.items()},
        "module_sha256": dict(sorted(modules.items())),
        "numbered_statements": len(found),
        "interpretation": [
            "The Cayley identity applies also in degree zero; the balanced sign bisection requires positive degree. The numerical 15/752 bound additionally needs triangle-freeness and the published unweighted signless bound.",
            "The rigidity classification requires triangle-freeness. The elementary graph edge sum describes the binary step graphon lifted from a finite simple graph. The equality proof is on the Lebesgue unit interval modulo null sets. The independence window uses compactness, finite approximation and published stability of both models. The general small-defect bound uses counting, compactness and the strongly regular sparse-half bound.",
            "The inertia quotient theorem treats the connected nonbipartite component. The physical result permits the closed simplex and uses the finite small-host input. The first-variation bound requires an interior local maximum. The induced-path application uses the paired-shore result. Treewidth requires global support minimality and maximality of the support itself, plus the small-host and separator input."
        ],
    }
    return result


def main() -> None:
    result=checked()
    out = ROOT / "build" / "companion-type-review.json"
    out.write_bytes((json.dumps(result, indent=2, ensure_ascii=False) + "\n").encode())
    print(f"{result['numbered_statements']} paired statements, {len(result['module_sha256'])} checked modules, sha256 {digest(out.read_bytes())}")


if __name__ == "__main__":
    main()
