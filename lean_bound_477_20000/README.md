# Lean 4.21.0 checks for the 477/20000 certificates

This small project makes the exact formal scope directly inspectable. It contains the **33 immutable sign modules** from the bound's frozen manifest and `AllSigns.lean`, which assembles their 13,530 strict inequalities. It uses `Std`, not Mathlib. Each input module has 410 integer numerators, a positive common denominator, an explicit negative maximum and a proof that every listed price is negative.

**It does not prove the complete weighted-graph theorem β < 477/20000.** The interpretation of all physical rows and all coefficient identities remains partly in the written and rational-checking layer. Those outstanding obligations cannot be replaced by an artificial axiom or a hypothesis restating the desired conclusion. No such axiom is introduced here. Source files and axiom output are public so readers can inspect this boundary themselves.

The exact-data correspondence, rational coverage and branch directions are checked separately by `../current_release/tools/verify_current_bound.py`. The frozen proof manifest's SHA-256 is 64e639a0632a0acfce947a174ab59036b72ea7b5076bd8756cd3de5a27d8feb9. This project preserves the sources byte-for-byte; the aggregator merely combines the existing sign theorems.

## Reproduce

Use official **Lean 4.21.0**. With a normal complete installation:

~~~sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 build.py --lean /path/to/lean-4.21.0/bin/lean
~~~

For the partial, pinned toolchain supplied in the earlier release, add `--stdlib /path/to/matching/standard-library/objects`. Do not mix revisions. The build uses one Lean thread, 60 seconds per module, writes fresh objects and literal axiom logs only under `.build/`, and refuses unexpected axioms. The allowed standard foundations are propext, Quot.sound and Classical.choice. No native_decide or Lean.ofReduceBool is allowed in this kit.

The release's existing-object package and newly generated receipts distinguish archived and fresh compilation. Reusing an archived object is not described as a new proof elaboration. The full graph-to-row connection remains open even if all these modules compile.

## Attribution

Research author: Javier Núñez Gallego-Albertos. The price certificates reuse and extend the matching-intersection construction and MIT permutation counter of Lluis Eriksson; see [credits and primary references](../ACKNOWLEDGMENTS.md). Lean's standard library and proof checker retain their upstream authorship and licenses. No new license is assigned to the author's original work.

Fresh public supplement: all 33 sign instances and their conjunction have now been compiled in Lean 4.21.0, one thread, each within 60 seconds. [Literal compiler receipts](verification/fresh-compilation.json). The complete weighted-graph theorem is still not formalized by this kit.
