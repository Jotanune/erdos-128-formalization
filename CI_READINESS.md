# Running the three checks

The [fast check](.github/workflows/quick.yml) runs on pushes and pull requests. The [exact replay](.github/workflows/arithmetic.yml) and [Lean proof](.github/workflows/formal.yml) have independent dispatch events. No job publishes or writes to repository contents. All use hosted Ubuntu 24.04, read-only contents, checkout without persisted credentials and pinned GitHub actions. No access token for a third-party service is used. Each action revision was resolved through GitHub with verified commit metadata.

## First run without changing main

GitHub [requires a manually dispatched workflow on the default branch](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/manually-run-a-workflow). The public main branch lacks these workflows. Publishing a single maintenance branch would exercise only the fast job.

After separate authorization, the owner can publish this exact commit to a new maintenance branch, then create the branch validation/v2-arithmetic at the same commit, then validation/v2-lean after checking the arithmetic report. Creation of each validation ref by the owner opts into that job and also triggers the fast check. Updates to existing validation refs do not start a new costly run. Confirm the refs do not already exist. Never force an update. For a failed run, use GitHub's rerun controls while the same-run artifacts remain available. No tag, release, pull request, change to main or Zenodo deposit is required. After a later authorized merge, dispatch directly. Remove the two initial branch triggers at that time.

## Cost and failure handling

The [public Linux runner specification](https://docs.github.com/en/actions/reference/runners/github-hosted-runners) is 4 CPUs, 16 GB RAM and 14 GB SSD. The [job limit](https://docs.github.com/en/actions/reference/limits) is six hours. Runtime demand and available capacity depend on the machine. The formal job checks at least 12 billion available disk bytes and 12 billion total bytes of memory, respecting a cgroup v2 memory cap. This is a conservative admission check. No peak memory measurement of a complete hosted run is available. If this check fails, inspect the runner image before changing the layout.

| Measured working files | Bytes |
|---|---:|
| Installed scientific sources and data | 1,603,319,150 |
| Numerical downloads | 685,408,733 |
| Installed support | 2,699,132,643 |
| Five expanded layers, sum before overwrites | 2,692,961,779 |
| Main objects | 2,666,743,904 |
| Main receipts | 3,539,326 |
| Audit directory | 41,243,016 |

The support download adds 1,446,222,341 bytes transiently before extraction of the layers. Its verified installer runs before removal of the temporary download. The formal checkout is sparse. These figures exclude Git metadata, filesystem overhead, temporary files, Python and runner services. Artifact storage is separate. A partial checkpoint contains up to about 2.67 GB before compression and expires after two days. The three numerical inputs are reauthenticated on each runner. The exact job uploads only reports and reader logs.

The formal workflow builds the 3,306-module main project. The one-third project has separate local instructions. One stage can attempt five resumable batches of up to 2,660 seconds each, followed by one audit with the same outer budget. The maximum combined driver budget is 266 minutes per 330-minute job. A successful early audit skips later stages. Only exit 75 permits continuation. The 59-second module limit is unchanged. The slowest recorded module took 54.82568 seconds. A slow runner can legitimately fail.

Only the immediately preceding job in the same run supplies objects. Before Lean reads them, the [checkpoint validator](maintenance/continuity.py) checks run, stage, commit, import closure, keys, source, data and object hashes against the published reference. It rejects foreign files and symlinks. Partial output is never a proof. The final gate requires exactly one completed audit, every predecessor successful, and all later stages skipped. Failure to upload the audit fails this gate. No new run imports an earlier run's arbitrary cache. If a timeout prevents upload, resume from the last successful stage within the same run. After expiration start a clean run.

Local tests passed actionlint 1.7.12, shell parsing, the final gate for each possible completion stage, rejection of all-partial and failed runs, and recovery of one authentic module. A changed run ID and a corrupt object were rejected. The [reproduction report](REPRODUCTION_REPORT.md) records actual arithmetic and terminal Lean tests. These local results do not validate hosted capacity or transfers.

## SonarQube Cloud

[Check 150757452147](https://github.com/Jotanune/erdos-128-formalization/runs/150757452147) ran from 18:51:35 to 18:59:08 UTC on 12 December 2026. GitHub reports cancelled, zero annotations, and a failure summary. The public component, analysis, queue and quality-gate lookups returned 404 for the supplied key. Activity returned 401. Neither a memory failure nor a quality gate failure is established.

An administrator should confirm project key, organization, region, GitHub App access and analysis method in [the linked project](https://sonarcloud.io/dashboard?id=Jotanune_erdos-128-formalization). Check the task ID, error details and background processing status under authenticated access. If automatic analysis is enabled, [Sonar documents that its logs are unavailable](https://docs.sonarsource.com/sonarqube-cloud/advanced-setup/automatic-analysis). Capture the failure details for support and retry against the same revision. If deeper logs are needed, plan a separate authorized switch to CI-based scanning of maintained Python code. Review historical and vendor exclusions explicitly. Never enable two analysis modes together, expose credentials to forks or suppress quality failures. Sonar cannot establish the Lean theorem. No settings have been changed.
