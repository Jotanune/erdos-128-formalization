# Integrating an independently audited scientific revision

Keep the released tree and maintenance branch as references. Start a separate private scientific branch from an identified commit. A change to the threshold, mathematical statement, hypothesis, proof, data reader, coefficients or trust boundary is scientific even if the corresponding diff is small. A citation correction or build improvement with the same proof objects is maintenance. The maintenance check deliberately refuses changes to the proof set.

## Receive without granting acceptance

Use the [intake tool](maintenance/integrate.py) for the current three-interface proof format. Work outside the checkout. Supply a JSON approval file and its SHA-256 obtained independently from the approved review record. The digest identifies the reviewed bytes. It does not authenticate the reviewer. Validate authorship, independence, scope and the review decision before using the tool. A digest calculated from an unsolicited incoming file provides no such assurance.

The approval contains decision accepted, scope finite-weighted-triangle-free, relation <, bound as a rational string, distinct author and reviewer identifiers, module, claims and artifacts. The claims map weighted, finite_strict and finite_weak to their fully qualified names, with the weighted declaration ending in original. Each artifact maps a role to path and sha256. Paths are relative to the input directory. Required roles are certificate, replay, replay_log, principal, closure, proof, review, paper_en and paper_es. The [recorded reader receipt](maintenance/evidence/rational.json) illustrates the expected schema. Files are read as data. The receiver never executes a submitted script.

~~~sh
python -I -S -B maintenance/integrate.py receive REVIEW_JSON REVIEW_SHA256 INPUT_DIR NEW_STAGE
python -I -S -B maintenance/integrate.py plan data/accord/board.bin
~~~

Receipt verifies the listed bytes, replay links, statement markers, dependency keys, acyclicity and recorded axiom lists. It stages the individual artifacts, a hash inventory and bilingual result snippets. It does not replace arbitrary numbers in old papers, approve a theorem or update a public DOI. The three string checks cannot validate mathematical meaning. A new interface or proof mechanism needs a reviewed adapter. A dry run on the already audited release and its fresh rational replay found 3,306 matching keys and object hashes. An incorrect digest was rejected. No private research inputs were inspected.

## Rebuild only affected components

The planner follows reverse import edges and registered data consumers. Its prediction concerns the frozen graph. For example, the data path in the example affects 31 modules and leaves 3,275 potential reuse candidates. No change was made to that file. New imports, global options, additional tools or unregistered data require a fresh dependency analysis. The planner is advisory.

For the scientific branch give the [build driver](v2/formal/build.py) a private copy of previously authenticated objects and receipts in a dedicated output directory. Never use writable hardlinks into an archive. With the verified upstream runtime, pass the new roots through the same replay entry point described in [the reproduction guide](REPRODUCING.md). The driver hashes Lean version, source, direct dependency keys and declared file hashes and checks the existing object bytes. A new compiler, Mathlib revision or build protocol requires a new cache namespace. Do not copy stale objects for removed modules. The released rebuild checker is pinned to the original graph and must reject a changed closure. Generate fresh reference records from the scientific build and compare them independently. Do not merely bless a new digest.

Replay every changed physical reader and its sign checks, recompute the coefficient comparison and coverage, then reconstruct the principal term graph and literal axiom outputs. Validate the public weighted and finite statements against the proof, including weights zero, odd order and the empty graph. A scientific release requires independent review and a clean reproduction before promotion. Preserve unfavourable findings.

## Papers and packaging

Use the staged snippets to edit the current-result paragraphs after review. Keep earlier bounds, comparisons and theorem-specific hypotheses. Rebuild only changed pairs, for example from the root with TeX Live 2026 available.

~~~sh
python -I -S -B v2/tools/papers.py --out ../typeset v2/documents/bound
~~~

Review both outputs, regenerate the per-paper receipts and article inventory, and distinguish the source DOI from any new version. For maintenance, the restricted index updater is `python maintenance/edition.py --write`. This cannot authorize a scientific change. Run the document, privacy, exact and formal checks appropriate to the new revision. For this branch the final packaging command is `python maintenance/package.py ../new-bundle` from a clean full clone. It validates links and hashes, records before and after Git blob IDs and verifies the output archive. The scientific successor must pin its own approved manifest and supplements before packaging. Publication and DOI allocation remain separate decisions.
