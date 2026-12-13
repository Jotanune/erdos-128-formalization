# Third-party review of the maintenance tree

Compared on 13 December 2026 against commit d26e5a482204e59e8509d5843cd43778425c6415. Rights remain with the respective holders. [Distribution notices](THIRD_PARTY_NOTICES.md) apply component by component. No general licence is granted here.

## HIGH · Two copies missing from the historical notice

In current_release/HYBRID_ERIKSSON_GLOBAL/margin/closure489 the following objects contradicted the old statement that third-party manuscripts were absent. This is a material provenance error. It does not show that redistribution was prohibited.

| Removed from the candidate | Bytes | SHA-256 at v2.0.0 |
|---|---:|---|
| frc6_BCL2103.14179.pdf | 126077 | ade5dd285af7a9226f4cc913e94f80808558398eab8d524762208327c2ef0985 |
| frc6_BCLpage4.png | 202590 | ce0704a3b21806c75029a6911bd366b18696bfa142d8c4fe4eae0766de1f8e03 |

The [arXiv original](https://arxiv.org/abs/2103.14179v1), *Max Cuts in Triangle-free Graphs*, by József Balogh, Felix Christian Clemen and Bernard Lidický, was submitted on 25 March 2021. A fresh [PDF](https://arxiv.org/pdf/2103.14179) matched the first digest exactly. The page header and figures in the PNG identify a raster rendering of page 4. The record links to [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), which permits sharing with attribution, a licence reference and indication of changes. Neither object is needed for the current proof. Both are now cited rather than bundled. The corrected notice supplies the missing attribution and describes the conversion.

The historical script frc6_freeze.py lists the PDF when assembling its snapshot. The PNG occurs only in historical manifests. For an exact historical replay use the original v2.0.0 tree, including these two files. The top-level PUBLICATION_MANIFEST.json, current_release/PUBLICATION_UPDATE_MANIFEST.json and current_release/SOURCE_SNAPSHOT.json describe past trees and must not be used to validate this candidate. No legacy manifest was rewritten. Publication of a new tree cannot retract old copies.

## MEDIUM · Vendored scientific dependencies

| Component and location | Independent check | Disposition and limits |
|---|---|---|
| [Eriksson MIT text](v2/formal/support/ERIKSSON_MIT_LICENSE) | The [matching](https://github.com/lluiseriksson/erdos128-matching-intersection/blob/b4e09ef25b7f0998e0ae1c01c39f795f07902fdb/LICENSE) and [non-edge](https://github.com/lluiseriksson/erdos-128-sparse-halves/blob/d13f1f25713df7509a71b565e3f5d40d3847714b/LICENSE) licences both hash to 8d3e798f4830466f0423a0da6de27a3dc984ced874a609149e379e1d4dd69ca0. Local text matches after line-ending normalization. | Preserve notice for earlier permutation code. Methodological credit is separately recorded in [acknowledgments](ACKNOWLEDGMENTS.md). |
| [Sparse case port](v2/formal/src/OMA/Sparse.lean) | The source header credits ashnewmanjones and marks the port. The Apache 2.0 licence matches the [upstream text](https://github.com/lefttosolve2/open-math-agents/blob/1f8c294eb8ce89a1ed00aa916a383fe6b47cfc4a/LICENSE) byte for byte. The NOTICE blob is beec8fdffac2c6d8cf70589cb7cd1011a4a9fe2a on both sides. | Keep the local [NOTICE](v2/formal/support/open-math-agents/NOTICE). Other source categories in that notice need not carry the Lean code licence. |
| NetworkX in current_release/HYBRID_ERIKSSON_GLOBAL/audit/pydeps | Compared with the [PyPI 3.5 wheel](https://pypi.org/project/networkx/3.5/#files), SHA-256 0030d386a9a06dee3565298b4a734b68589749a544acbb6c412dc9e2489ec6ec. The cached wheel matches. Of 597 tracked installation files, 594 including all six PNG test fixtures match exactly. Differences are INSTALLER, REQUESTED and RECORD. | Added missing explicit three-clause BSD attribution. Retain the package notice and file headers. Keep the archived cache out of a lightweight distribution. |
| Lean, Mathlib and imports | All 11 SHA-256 entries in [runtime provenance](runtime/licenses/provenance.json) and all 12 licence-related digests in [extensions](v2/formal/support/extensions.json) match. All 14 files in extensions.sqfs were independently unpacked and matched their olean digests. Filesystem timestamp restoration warnings did not affect content. | Preserve originals. Integrity checks on objects do not establish mathematical validity or audit the entire upstream toolchain. |
| TeX Live, CTAN and fonts | [Historical inventory](SCIENTIFIC_MANIFEST.json) records runtime/tex/LICENSE.TL and LICENSE.CTAN in separate reproduction support. | Keep the support distribution and package-specific notices together. No new runtime or font bundle. The full separate runtime was not relicensed or checked package by package in this pass. |
| Three-part numerical data | [Original authors' project](https://lidicky.name/pub/10problems/) identified in the notices. The mathematical input and this project's integer factors have distinct provenance. | Cite the source. No blanket permission to redistribute upstream archives is inferred. No independent code-similarity audit of every generated row is claimed. |

For a lightweight review copy retain the entire v2 subtree, credits, the notices and the referenced licence texts, including runtime/licenses. Keep the tagged archive as the reference for historical reproducibility. No review of the terms of a third-party component assigns a licence to the author's original contribution.
