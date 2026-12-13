# Reproduction evidence · maintenance clone

The baseline is [identified here](AUDIT_INITIAL.md). Local times below measure individual operations, with other work on the machine. They are not forecasts.

| Test | Observation | Boundary |
|---|---|---|
| Candidate, CPython 3.12.10, v2/tools/verify.py | 6.065 seconds, exit 0 | Integrity, recorded proof evidence and finite tables. |
| Released source extraction followed by install, full verification and crosswalk | 339.341 seconds for the verification command, exit 0 | 4,523 sources, 3,333 data members, 25 exact members and 3,308 record members. The 13,626,760 contributions matched. |
| Exact certificate replay | 687.785 seconds including unpacking and final hash checks. All 31 readers and 3 controls passed. | The inner replay reported 650.735 seconds. Inputs unchanged. |
| Lean objects | 3,306 SHA-256 comparisons with v2/reference/closure.json | Reused objects from the independent frozen build. |
| Lake 5.0.0-6741444, Lean 4.21.0, single thread, Linux under WSL | 2.403 seconds indexing, 10.340 seconds building Review, 5.530 seconds for the separate lake env inspection | The target imports the actual proof. The first run on a Windows-mounted filesystem timed out. A native Linux scratch directory and the merged read-only layers avoided the input bottleneck. |
| Final source via lake env lean | 12.892 seconds, SHA-256 4a07076f1f762d55ed3e16f51209dbb6917e440ab605384a3c7e9497831d88d1 | Identical rebuilt object for Bound23.Final. No cold rebuild of its dependencies in this audit. |
| Typesetting | [18 editions and packages](BIBLIOGRAPHY_AUDIT.md) | Local TeX Live 2026. First and last pages of both revised principal PDFs were visually inspected. No arXiv submission. |

## Direct output from the Lake inspection

~~~
'L128.Bound23.original' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.finite_strict' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.finite_weak' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
~~~

The supplied [dependency tables](v2/COMPUTATION.md) expose the compiler trust boundary. The formal partition inputs have proofs. The independent Python argument treats them as mathematical inputs. No Lean proof source in the published closure changed.

## Automation

Run the [quick checks](QUICKSTART.md) from a full clone. For separate asset copies run `python maintenance/deposit.py PATH_TO_ORIGINAL_ASSETS`. The two [reproduction workflows](CI_READINESS.md) use the official release URLs and pinned manifests. The [arithmetic job](.github/workflows/arithmetic.yml) saves the contribution log and reader receipts. The [formal job](.github/workflows/formal.yml) targets the main closure only. It passes a same-run artifact between five serial jobs on public Ubuntu runners. Each attempts at most five resumable batches. Only code 75 permits continuation. The final job fails unless the proof graph audit completes. The slowest archived module took 54.82568 seconds under a 59-second limit. A slower machine can fail that limit, and such a failure must be investigated. The earlier reference build recorded 43,445.78996 aggregate module seconds. That is why a single [hosted job](https://docs.github.com/en/actions/reference/limits) is inadequate. The separate one-third reconstruction remains available in [steps 4–5](REPRODUCING.md).

No workflow has been dispatched. actionlint 1.7.12 checked the workflow syntax. Runner capacity, artifact transfers and network access still require a hosted trial. A second local run extracted all five layers with unsquashfs under an unprivileged Linux user and rebuilt the same final object in 13.131 seconds. The Lake tests used the published overlay. No remote success badge is warranted. The earlier SonarCloud cancellation remains unexplained. No scanner settings have been changed.

The full maintenance clone also passed CFF schema validation and the bilingual citation checks. A temporary unlisted Lean source was rejected by the source-set control. The historical reading view was generated in a separate directory. Each workflow passed actionlint and the shell entry points passed bash syntax checks.

Local outputs include the [baseline crosswalk](maintenance/evidence/release-crosswalk.txt), [rational receipt](maintenance/evidence/rational.json), [reader log](maintenance/evidence/rational.txt) and [Lake build](maintenance/evidence/lake-review.txt). The full-clone document check took 10.218 seconds before these evidence links were added.
