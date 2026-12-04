# Verification scope and trust base

The scientific contribution is the combination of mathematical arguments, their exact finite certificate instances, and the connection between physical graph quantities and those certificates. Successful compilation of a generic checker alone is insufficient. The released Lean instances verify the complete forest and all 17 coloured dual assemblies.

| Item | Exact scope |
|---|---|
| Universal theorem | Every finite simple triangle-free graph with a real normalized weight in the closed simplex; beta < 49/2000 - 2^(-7000000), conditional on the explicitly stated published ordinary cut bounds |
| Forest | 99,075 rational leaves; roots 189 + 98,886; closed subdivisions, boundary coverage and shifted threshold |
| Coloured duals | 17 exact certificates; 76,196 positive linear multipliers in 115 row families; Gram and projection terms attached to original boxes; 867 incoming leaves excluded under the registered regional inputs |
| Remaining frontier | 16 origins / 3,208 leaves at target 489/20000, deliberately still open |
| Formal library | 2,443 new + 94 historical research modules; 7,329 new declarations, including definitions and finite data |
| Axiom evidence | Literal compiler output per module; 1,068 new declarations depend directly or transitively on Lean.ofReduceBool; 19 historical modules use compiled evaluation |
| Cold reconstruction before freezing | 2,476 modules independently elaborated in staging, plus 61 independently re-elaborated earlier with matching sources/imports; all 2,537 closures authenticated |
| Final capsule extraction | All 19,663 inventoried files authenticated; the Lean step copied and checked independent cold objects into a fresh output directory rather than elaborating them a third time |
| Documents | Eight PDF rebuilds with bibliographies, and four isolated English submission rebuilds; identical PDF hashes, no undefined references/citations, no severe overfull boxes |

The ordinary cut inputs are the published global bound 2/47 and the bound 1/25 outside the density window, with their actual endpoints and quantifiers. Some later regional statements also use published partition results. The stronger signless spectral bound 7/50 is a preprint input, whereas 15/94 is a published input. Graphon compactness, approximation and cited finite classifications enter precisely the results that list them. These are mathematical hypotheses of the relevant Lean theorems, not newly declared axioms.

The standard foundational axioms are `propext`, `Quot.sound` and `Classical.choice`. Some finite enumerations use `Lean.ofReduceBool`; their trust base includes the Lean compiler and runtime, with the frozen native sources, plugins and rebuild recipes. The axiom inventories identify inherited compiled-evaluation dependencies as well as direct uses. The release makes no claim that every proof uses only kernel reduction.

`audit/lean_suite_manifest.json`, `proofs/*/receipts/`, `audit/clean/proofs/` and `SCIENTIFIC_MANIFEST.json` preserve the evidence in machine-readable form. `tools/verify_publication.py` authenticates the selected files and evidence; `lean`, `regional` and `papers` in the original portable program perform the separate actual reconstructions. A hash check must not be described as a new mathematical replay.

The release is author-issued and has not acquired specialist peer review merely through automated checking. Computational and AI assistance are disclosed in the articles and README. Problems still open in the papers remain open in this repository.
