# Files in the scientific distribution

The same named files are distributed through the [GitHub release](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v2.0.0) and [Zenodo](https://doi.org/10.5281/zenodo.25121164). For a specific article start with [the index](v2/ARTICLES.md). To verify the complete edition, use the [reproduction guide](REPRODUCING.md).

| File | Contents | When needed |
|---|---|---|
| `erdos128-v2-sources.tar.gz` | The root documentation, nine paired papers, Lean sources, verification scripts, manifests, internal reviews and third-party notices for this edition | Standalone alternative to a Git checkout |
| `erdos128-v2-data.tar.gz` | Exact data consumed by the proof modules, placed under `v2/formal/src/data/` | Recompiling the main project and checking the correspondence of integer ledgers |
| `erdos128-v2-exact.zip` | The rational certificate package, 31 readers, controls, inverse calculations and six streams of exact summands | Independent rational replay |
| `erdos128-v2-records.tar.gz` | Individual Lean compilation receipts and the compressed proof-dependency graphs | Auditing the recorded build |
| `erdos128-v2-arxiv.zip` | Eighteen separate submission archives, each with a main TeX file, typeset bibliography and the cited ancillary material | Typesetting one paper without the surrounding project |
| Eighteen individual PDFs | One per paper and language | Reading and citation |
| `SHA256SUMS` | SHA-256 of every other release asset, by file name | Integrity check |

The supplements have their own extracted member inventories in [the edition manifest](v2/MANIFEST.json). The source package is a self-contained snapshot of the **new** edition's sources. It omits the historical source tree and the unchanged [runtime archive](https://github.com/Jotanune/erdos-128-formalization/releases/download/v1.0.0/erdos128-reproduction-support.tar.gz). The latter is 1,446,222,341 bytes with SHA-256 `48f58a8f02558916be734f7e92637b2cbc6db1d7cb0b2698122ba5220b6eabc9`. It includes Lean, the matching library cache and TeX. The small additional Mathlib layer for this edition is included in the sources with its [provenance](v2/formal/support/extensions.json).

The dependencies used by the one-third degree paper are stored separately under [`v2/third/`](v2/third/) and [`v2/hex_extension/`](v2/hex_extension/). Older source files imported there are included to allow a clean build without the original working directory. Every Lean project proof is rebuilt from source. Distributed library objects are upstream dependencies.

## Material outside this distribution

The versioned [earlier editions](PUBLICATION_STATUS.md) retain their own files and terms of access. Exploratory solver states, rejected bounds, scratch work, private notes, session histories, local configuration and recovery copies are not research dependencies. The inventory records negative outcomes that affect interpretation. Large numerical inputs are published as compressed supplements to preserve the relative paths of the readers without storing duplicate build trees in Git.

The [rights and notices](THIRD_PARTY_NOTICES.md) explain the scope of the upstream licences. The submission packages are prepared for typesetting. Their availability does not imply submission to or endorsement by arXiv.
