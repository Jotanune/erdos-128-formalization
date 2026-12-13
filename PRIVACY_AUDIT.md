# Privacy and archive screening

Review date 13 December 2026. Comparison tree d26e5a482204e59e8509d5843cd43778425c6415. No value resembling a credential is reproduced here.

## Findings and disposition

| Severity and location | Evidence and consequence | Action, test and residual risk |
|---|---|---|
| MEDIUM · Historical Windows build receipts | Nine files contain a local account path. These include four JSON files under audit/build, audit/lean_suite_manifest.json, the archived catalogue density receipt and three historical diagnostics under current_release (lower.log, c2_slab_verify.err, update_p242.err). A short local account label is unnecessary in a new distribution. | Preserved as frozen evidence only. A scan that includes escaped JSON finds more cases than a search for single backslashes. Keep these out of new review bundles. Old tags remain publicly readable. |
| LOW · Historical project paths | 55 files contain absolute Windows project locations, including diagnostic logs, numerical bank files and earlier audit status reports. Six overlap the preceding group. There are 58 distinct Windows matches in total. | Do not use absolute paths as replay instructions. Kept for historical hashes. A changed file loses the exact-blob exception. |
| LOW · Linux dependency paths | Three real home paths in audit/lean_suite/ENTORNO_MEDIBLE.md, audit/tools/extract_measure.py and the old c2_global/finite_lift/lean_stage.sh identify a build environment. | Historical scripts remain environment-specific. The current proof should be run from its own reproduction guide. No private login material was found there. |
| INFORMATIONAL · NetworkX | Two home-like strings in hits_alg.py and link_prediction.py are parts of public URLs. Each is repeated in a cached wheel. | Compared against the original wheel. No redaction of upstream references. |
| MEDIUM · Hidden historical tree | The 17 tracked files under primary/repo/.aporithm comprise six JSON records, six Python files and five Markdown notes. Their role is mathematical evidence and review history. A filename labelling a package private does not establish that it contains credentials. One note overlaps the project-path group. | Preserve source hashes. Exclude from newly assembled lightweight packages. Added an ignore rule for new local state. No new research tree was consulted or imported. |
| MEDIUM · Third-party contact data | The BCL manuscript contained author addresses. These were public academic contacts but unnecessary for this tree. | Omitted the manuscript and page rendering in this candidate. See the [third-party review](THIRD_PARTY_AUDIT.md). Public author credits and upstream copyright notices remain. |

## Method and evidence

The initial maintenance scan covered 20,284 working-tree paths and 13,413 nested entries, including 49 PDF occurrences. It returned no unreviewed alerts. This count includes in-progress documentation. Rerun after each change. The script reports historical exemptions separately from newly detected problems.

Run from the root of a full clone with Python and pypdf 6.21.4. Use **python maintenance/privacy.py** for the current tree. The tool considers tracked files and non-ignored untracked additions, including names. A frozen exception for locations or sensitive directory names requires the same path and Git blob as the reference commit. Credential signatures always run. The same image check blocks new SquashFS objects until reviewed. Do not copy ignored local files into a distribution.

**python maintenance/privacy.py --history** is a diagnostic inventory. It deliberately exits nonzero for historical paths and opaque images. It walked all eight commits reachable locally during the initial review, scanning 17,949 distinct Git objects of types blob, commit or tag. It processed 13,353 additional nested entries including decompressed streams, 2,053 ZIP containers including NumPy archives, 22 tar containers and 50 PDF occurrences. The 83 findings were 65 location matches, 17 sensitive names and one filesystem image. There were no credential signature hits or unreadable objects. The image was separately unpacked with one worker. All 14 library objects matched their recorded hashes and passed the same raw byte checks.

A separate streaming pass over the 24 local release assets under the frozen staging area visited 11,916 entries including containers and repeated files. It checked 1,981,918,691 bytes of non-PDF payload and 36 PDF occurrences including duplicates. Searches for the same path and credential patterns returned no hits. This tests local release bytes, not independent downloads.

Scanning covers raw bytes, JSON escaping, paths, known key and token formats, PDFs including metadata and extracted text, ZIP, tar, gzip and bzip2. No pickle was executed. Synthetic tests flagged a nested ZIP/gzip token, a new local path, a private filename and a malformed gzip stream. No automated scan proves absence of secrets. It cannot reliably identify arbitrary encoded data, steganography, unpublished mathematics or all personal information in free text. Git history here means locally reachable objects only. It excludes forks, deleted remote refs and private machines.

New suspected secrets require a confidential review at the reported location before release. If confirmed, revoke or rotate the credential at the issuer first, inspect activity and remove the exposure from new packages. Changing published history requires separate authorization.
