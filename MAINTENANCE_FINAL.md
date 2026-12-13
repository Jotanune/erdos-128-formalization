# Maintenance closeout · local candidate, 13 December 2026

This is a derivative of [the deposited version](https://doi.org/10.5281/zenodo.25121164). It has no new DOI or release tag. The citation file identifies the deposited version only. The article inventory compares every PDF, TeX file and submission package to the deposited ledger. Eight revised editions carry local-maintenance status and ten unchanged editions retain 2.0.0. The source index separates its base commit from the revision. The bundle ledger records the actual candidate commit. The Git history and previous releases remain intact.

## Completed locally

* [Historical classification](HISTORICAL_LINKS.md) and a generated reader for 43 documents. The 207 remaining occurrences include 67 recoveries, three writers, two references to one upstream source, 134 unlocated references and one mathematical expression misread as a link. The existing 45 basename leads still require provenance checks.
* [Lean maintenance study](LEAN_COMPACTION.md) and a deterministic prototype that emits 204 byte-identical modules. No mathematical proof or evaluation mechanism changed.
* [Workflow controls](CI_READINESS.md), including exact dependency pins, interruption checks and the separation of completed audits from partial stages. Local tests cover the controls and do not claim remote execution.
* [Incremental intake and change planning](INCREMENTAL.md) tested against the audited public bound. The exact proof, arithmetic and typesetting evidence is described in the [reproduction report](REPRODUCTION_REPORT.md).

## Partial or blocked

The old PDF is required by the historical inventory generator. Its bytes and the image can be restored in an isolated copy. The two missing historical Lean objects already prevented a complete reproduction from the tag alone. The current proof does not depend on them. Unavailable links are labelled in the reader, without editing the frozen originals.

The proof dependencies were not rebuilt from scratch for this maintenance pass. There was no scientific change to justify that cost. The prior checks of the terminal module and exact replay remain applicable. Future scientific inputs require a new independent review. The automation cannot validate reviewer identity, prove an altered statement, or decide priority.

## Requires external authorization

No ref was pushed. Remote validation requires making this candidate public and running the three checks as described in the [first-run procedure](CI_READINESS.md). Resource use on the hosted runners remains unmeasured. The cancelled SonarCloud check requires authenticated project diagnostics. No scanner, account, licence, tag, repository setting, DOI or release was changed.

## Optional follow-up

Recover missing historical evidence when independently sourced. Consider expanding the two code-generation templates only after comparing proof terms, axioms and clean-build resource use. Review whether separate article records are warranted when editorial histories diverge.

## Independent internal review

The reviewer checked the preliminary archive against Git and identified two intake weaknesses. Author and reviewer identifiers now undergo Unicode, whitespace and case normalization. Compiler records with malformed hashes or explicit failure are rejected. The negative controls exercise both cases. Identity validation and scientific acceptance still require an independent reviewer. The special first-run branch triggers are documented in the CI guide.
