# Rights and notices for edition 2.0.0

Javier Núñez Gallego-Albertos is the author of the papers in this collection. Public access permits inspection and citation. No new licence is assigned to the author's original papers, proofs, certificates or software. Rights in third-party material remain with the respective holders. [Attribution](ACKNOWLEDGMENTS.md) and [the bibliography](RELATED_WORK.md) distinguish source reuse from mathematical antecedents.

* The adaptation in [`Sparse.lean`](v2/formal/src/OMA/Sparse.lean) identifies its author, revision and input digest. It ports the sparse-case counting argument from [ashnewmanjones in Open Math Agents](https://github.com/lefttosolve2/open-math-agents/tree/1f8c294eb8ce89a1ed00aa916a383fe6b47cfc4a) to this Lean release in a local namespace. The original [Apache 2.0 licence](v2/formal/support/open-math-agents/LICENSE) and [NOTICE](v2/formal/support/open-math-agents/NOTICE) are included.
* Lluis Eriksson's [MIT notice](v2/formal/support/ERIKSSON_MIT_LICENSE) is retained with the research sources. See the [earlier code](https://github.com/lluiseriksson/erdos128-matching-intersection/tree/b4e09ef25b7f0998e0ae1c01c39f795f07902fdb) and the version-specific note below.
* The [Mathlib supplement](v2/formal/support/extensions.json) contains the provenance of the additional compiled library objects. These belong to Mathlib 4.21.0 under its upstream terms. [Runtime notices](runtime/licenses/) and [library revisions](runtime/lake-manifest.json) accompany this distribution. The large unchanged build environment is supplied through the [original support release](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v1.0.0).
* For the three-part calculation, the starting numerical information comes from [Balogh, Clemen and Lidický](https://lidicky.name/pub/10problems/). This release provides its own integer factors, proof, and readers. It does not redistribute the authors' programs or their archive.

## Earlier editions

### Additional attribution in v1.1.0

The stronger 477/20000 proof reuses and extends Lluis Eriksson's matching-intersection construction and exact MIT permutation kernel, revision b4e09ef25b7f0998e0ae1c01c39f795f07902fdb. See `current_release/HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/ERIKSSON_MIT_LICENSE` and both source repository LICENSE files. These notices are preserved. The earlier source tree also included an arXiv manuscript and a rendering of page 4. See the attribution and correction below. No new license is assigned to Javier Núñez Gallego-Albertos's original work.

The following notices describe the original frozen suite and its separate pinned dependency support.

### Rights and third-party notices

The original articles, research proofs and certificates are attributed to **Javier Núñez Gallego-Albertos**. No distribution license has been assigned to that original work in this release. Repository publication does not apply the dependency licenses to the author's material.

Lean, Mathlib and their pinned dependencies retain their original licenses. Unchanged license texts, commit links and hashes are preserved in `runtime/licenses/` and `runtime/licenses/provenance.json`. This includes the Lean Apache 2.0 license and bundled-library notices, Mathlib Apache 2.0, and the notices for Batteries, Aesop, Qq, ProofWidgets, Cli, ImportGraph, LeanSearchClient and Plausible. The small upstream native helper sources retain their original headers and are covered by those upstream notices.

The reproduction support includes the original reduced TeX Live runtime with its `runtime/tex/LICENSE.TL` and `LICENSE.CTAN`, package copyright headers and font notices. TeX Live is a collection of packages with individual licenses; its license is not a license for the research papers. The pinned scientific inventory identifies every included runtime file. The historical tags preserve their original contents. The maintenance snapshot uses links for the manuscript described below.

## Correction to the historical distribution notice

Earlier trees contained József Balogh, Felix Christian Clemen and Bernard Lidický, [Max Cuts in Triangle-free Graphs](https://arxiv.org/abs/2103.14179v1), 25 March 2021, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). They contained the unmodified PDF and a raster rendering of page 4. Both are omitted from this maintenance tree. The [audit](THIRD_PARTY_AUDIT.md) records the digests and historical location.

The historical Python environment includes NetworkX 3.5, copyright 2004–2025 NetworkX Developers, under the [three-clause BSD licence](https://github.com/Jotanune/erdos-128-formalization/blob/d26e5a482204e59e8509d5843cd43778425c6415/current_release/HYBRID_ERIKSSON_GLOBAL/audit/pydeps/networkx-3.5.dist-info/licenses/LICENSE.txt). Its licence and notices also cover the included NetworkX test images under the upstream distribution terms. See the upstream package for file-specific notices.

The unmodified [CFF 1.2.0 schema](https://github.com/citation-file-format/citation-file-format/blob/1.2.0/schema.json) in maintenance/schema.json is by the Citation File Format authors, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The pinned validation packages are installed separately.
