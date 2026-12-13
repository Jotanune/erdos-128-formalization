# Baseline inspection · 13 December 2026

The public main branch and peeled v2.0.0 both returned d26e5a482204e59e8509d5843cd43778425c6415. The annotated tag object was 0917ab2e5ffee89d54988446184ad02fbe545d3c and the tree was a087a5c522cb7b8e47f558f52eb08a304ab351b0. Work takes place in a separate clone with no remote. The only scientific inputs are the public tree and its released evidence. The review does not cover subsequent research.

## Inventory

The source [tree](https://github.com/Jotanune/erdos-128-formalization/tree/d26e5a482204e59e8509d5843cd43778425c6415) has 20,279 tracked files totalling 829,204,238 bytes. The largest sets are current_release (6,406), proofs (5,163), v2 (4,498), audit (3,342) and primary (588). The name current_release is historical. Begin with [v2](v2/ARTICLES.md). Its nine papers have two editions each. The four previous pairs live in main_paper and companions. The two formal projects share 18 modules. Their 3,306 and 636 source sets represent 3,924 distinct Lean sources. [The proof map](FORMAL_MAP.md) distinguishes root statements from helper counts. Six terminal certificates are connected to the weighted problem. The [release procedure](REPRODUCING.md) separates three supplements, runtime support, numerical readers, formal compilation and proof term inspection.

The [GitHub release](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v2.0.0) is dated 2026-12-12 18:53:27 UTC. [Zenodo](https://zenodo.org/records/25121164) lists the same title as CITATION.cff, Javier Núñez Gallego-Albertos, Dataset, version 2.0.0, date 2026-12-12 and [concept DOI](https://doi.org/10.5281/zenodo.24823077). Both SHA256SUMS downloads had SHA-256 4a4e2fea54a5c2f2a2f5d15644094ad40099a70a34774347e16d580056a61f5e. All 24 local assets matched GitHub SHA-256 and Zenodo MD5. This checks the published metadata against stored bytes. Only the checksum lists were newly downloaded in full from both channels.

## Triage

| Severity | Location and evidence | Consequence and disposition |
|---|---|---|
| HIGH | v2/documents/bound, introduction and references in both languages | Missing primary history and attribution can mislead readers about precedence. See [bibliography review](BIBLIOGRAPHY_AUDIT.md). |
| HIGH | current_release, closure489 PDF and page image | The denial of manuscript redistribution was inaccurate. See [rights review](THIRD_PARTY_AUDIT.md). |
| MEDIUM | Historical receipts, logs, JSON, compiled archives | Reusable private paths occur in frozen files. [Screening](PRIVACY_AUDIT.md) distinguishes upstream examples. |
| MEDIUM | v2/heritage/INVENTORY.md, Cayley and rigidity | Project-level classifications obscure the status of individual formal statements. See [historical review](HISTORICAL_REVIEW.md). |
| MEDIUM | 43 archived Markdown documents | 298 unresolved local references remain in byte-preserved sources. They need a separate navigation layer. |
| MEDIUM | Repository root, workflows, v2/formal | No conventional Lake reader or automated checks. The recorded aggregate Lean time already exceeds one hosted job. |
| LOW | CITATION.cff, v2/articles.json | A local editorial revision must distinguish new bytes from the citable deposit. |
| INFORMATIONAL | GitHub check for the audited commit | SonarCloud Code Analysis returned cancelled with “The last analysis has failed.” Public component lookup returned HTTP 404. No detailed cause established. |

No critical disclosure or contradiction in the principal result was identified at intake. This is an internal audit. See [subsequent tests](AUDIT_FINAL.md) before relying on the candidate.
