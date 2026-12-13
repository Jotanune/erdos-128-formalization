# Historical references and the missing freeze inputs

This supplement concerns [the public tree](https://github.com/Jotanune/erdos-128-formalization/tree/d26e5a482204e59e8509d5843cd43778425c6415). An unavailable file has not been recovered from an unpublished research directory. No result depends for its acceptance here on a guessed destination.

## MEDIUM · References lacking an initial destination

The [link inventory](maintenance/archive-links.json) records 298 occurrences including repeated citations. This [second pass](maintenance/pending-links.json) classifies the 207 entries without a destination after the first 91 leads. The index is zero-based. The 207 occurrences span 155 distinct target paths. They are historical cross-references, not 207 missing proof obligations.

| Classification | Occurrences | Distinct paths | Test and limit |
|---|---:|---:|---|
| Recoverable | 67 | 55 | All 63 Lean references match source digests in the archived Lean manifest. For the Fubini receipt only one of two files matches its original receipt digest. The height ledger has the article-relative path and recorded digest. Two copied density reports are identical to the report beside the cited data, and all three data copies match. Each replacement was checked against the publication manifest. |
| Generated | 3 | 3 | The measure-dependency, catalogue-acceptance and coloured-type scripts contain explicit writers. These are instructions for provenance, not links to recreated output. Their environments and upstream inputs are not all preserved. |
| External supplement | 2 | 1 | The [Eriksson source](https://github.com/lluiseriksson/erdos128-matching-intersection/blob/b4e09ef25b7f0998e0ae1c01c39f795f07902fdb/paper/erdos128_matching_intersection.tex) was downloaded at the pinned revision and its SHA-256 recorded. No identical unpublished local copy is assumed. The offline check verifies the inventory, without downloading this source. |
| Unrecoverable from the evidence reviewed | 135 | 96 | 134 historical references have no authenticated target or identified writer. Index 281 is a parser false positive in the mathematical expression on line 17 of the archived adversary note for cycle b08. It is included for reconciliation and needs no file. Files of the same name in other cycles are insufficient evidence. |

From the root of a full clone run **python -I -S -B maintenance/history.py**. This recomputes classifications, checks the referenced hashes and compares the result with the checked-in ledger. It fails on new unmatched entries. The ledger records a null replacement for every unresolved item. The 91 earlier leads retain their original confidence levels.

## HIGH · Effect of the two historical omissions

The [rights audit](THIRD_PARTY_AUDIT.md) identifies the article and page rendering. Removing the page image affects old inventories only. The PDF also occurs in the legacy [snapshot builder](https://github.com/Jotanune/erdos-128-formalization/blob/d26e5a482204e59e8509d5843cd43778425c6415/current_release/HYBRID_ERIKSSON_GLOBAL/margin/closure489/frc6_freeze.py) at lines 28 and 36. It contributes bytes to a final digest, not a mathematical test. The [historical receipt](https://github.com/Jotanune/erdos-128-formalization/blob/d26e5a482204e59e8509d5843cd43778425c6415/current_release/HYBRID_ERIKSSON_GLOBAL/margin/closure489/frc6_verified.json) records its SHA-256. Neither object is in the current v2 proof inputs.

To inspect the historical objects privately, choose a **new directory outside the clone** and run

~~~sh
python -I -S -B maintenance/history.py --restore ../historical-reference-copy
~~~

This command was tested on a separate directory. It copies only the two objects from the immutable Git commit, preserving relative paths and checking each digest. It refuses to overwrite an existing directory. Do not include that directory in a new distribution. For all other legacy files use a separate checkout of the original tag.

Restoring the PDF removes the new hash dependency failure. The original freeze is still **not independently rerunnable from the tagged tree alone**. Two generated objects, FractionalSix.olean and FractionalSixLift.olean, were already absent from the source tag. The original Lean launcher assumes a machine-specific mount layout. The remaining local inputs listed in the receipt, the three external input digests and all 32 floor-source hashes match. This checks dependencies, not the mathematical argument of the old freezer. No claim is made that the legacy experiment proves the current theorem.
