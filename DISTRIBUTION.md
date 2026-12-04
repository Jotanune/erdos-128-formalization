# Distribution, exclusions and later archival deposit

The Git tree contains the 2,537 research Lean sources, original compilation/axiom receipts, final paper sources and PDFs, four arXiv archives, rational/finite certificates, mathematical audit records and their verifiers. Their relative paths are preserved. `PUBLICATION_MANIFEST.json` gives the exact distributed inventory and identifies every source taken unchanged from the frozen capsule.

One release asset, `erdos128-reproduction-support.tar.gz`, provides the pinned compiler, nonredundant official dependency layers, reference proof objects and typesetting runtime needed for exact offline reconstruction. It is below 2 GiB and avoids large generated binaries in Git history. Its licenses and digest are recorded with the distribution. No authentication data are required inside the asset.

The intact original `ERDOS128_SCIENTIFIC_RELEASE.tar.gz` is 2,379,536,456 bytes (SHA-256 `ccfe843e4683fb265c745950a84e3d5ba70925451b00a38fd8b2218a8089d088`). It is not split, overwritten or uploaded here. GitHub allows at most 2 GiB per release asset and blocks Git blobs over 100 MiB. The selected Git tree and support asset respect those limits. See [GitHub release limits](https://docs.github.com/en/repositories/releasing-projects-on-github/about-releases) and [Git blob limits](https://docs.github.com/en/repositories/working-with-files/managing-large-files/about-large-files-on-github).

Excluded material comprises private historical catalogues and source-document archives, earlier drafts and campaign reports, private correspondence or workflow records, workstation-specific discovery/configuration, failed intermediate tracebacks, the original archive freezer, and redundant temporary workspaces. Third-party manuscripts are linked bibliographically instead of redistributed. Mathematical data and complete proof sources needed for the published statements are retained. The complete per-file exclusion report stays in the author's local publication workspace; only aggregate reasons and scientific source hashes are distributed.

The unchanged scientific inventory describes the larger original capsule. Some of its paths are intentionally absent from this selective distribution; use the publication inventory for the GitHub selection. Original capsule acceptance and selected-distribution integrity are separate checks. No change has been made to a theorem or acceptance threshold to accommodate the distribution.

## Zenodo preparation

No DOI is claimed or invented. Before a public Zenodo deposit, inspect the archive intended for disclosure separately: the original offline capsule contains private historical material and should not be made public wholesale without that review. The scientifically complete privacy-filtered sources and support can be deposited instead, with their own manifest, retaining the original capsule digest as a provenance anchor.

Once the author is ready to make this GitHub repository public:

1. Sign in to Zenodo with GitHub and enable archival for `Jotanune/erdos-128-formalization` in the GitHub integration.
2. Decide the distribution license for the original work before publishing Zenodo metadata. The repository currently assigns none; dependency licenses must remain intact.
3. Use a new release, for example `v1.0.1`, if the existing private release is not ingested retrospectively. Alternatively create a manual Zenodo deposit of the reviewed source archive and support asset, preserving their hashes.
4. Set the sole author to Javier Núñez Gallego-Albertos, record the version, exact publication date and repository commit, and relate the four papers and the GitHub release. Review all file visibility settings.
5. After Zenodo issues the version DOI and concept DOI, add the actual identifiers to `CITATION.cff`, the README and release metadata. Keep v1.0.0 immutable and record later metadata changes in a subsequent commit/release.

See the official [Zenodo GitHub integration documentation](https://docs.github.com/en/repositories/archiving-a-github-repository/referencing-and-citing-content). The archived deposit is a record of availability, not peer review.
