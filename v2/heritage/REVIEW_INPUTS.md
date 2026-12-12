# Reproducing the supplementary cross-checks

`REVIEW_INPUTS.json` gives the 27 additional files for auditing and
optional regeneration beyond the Lean build inputs. Its keys are relative
to the formal project root supplied as `--formal`. Their total size is
14,562,820 bytes. Use Python 3.11 or later with assertions enabled and
keep the readers in one directory. For scripts checking the formal
receipts, build the named modules before running the reader.

| Additional files | Purpose |
|---|---|
| `emit_balance_gram.py`, `src/data/balance/gram.json` | Coordinate order and exact matrices. The checker reads the coordinate tuple as data. It does not import the generator. |
| `emit_density.py` | Read-only check of the integer data in the low-density proof. Supply `--anc` followed by the density paper’s ancillary directory. |
| `emit_even.py`, `src/data/even/index.json` | Independent calculation of the order-eight Gram block normalizations and individual column sums. |
| `emit_colours.py`, `emit_colours_orbits.py`, `emit_colours_signs.py` | Optional regeneration of the literal tables and sign batches for the three-colour proof. |
| `src/data/chambers/{index,restriction,scales}.json` | Quota dispatch, identification of repeated five-root rules and restricted coordinates. |
| `src/data/projection/colour{4,5,6}.json` | The root templates and order of conditional squares. |
| `src/data/projection/atom{A,B,C,D,E}.json` and corresponding `atom?witness.bin` | Dimensions and per-assignment relabellings for the independent orbit calculation. |
| `src/data/projection/market/ticket{b,d,e}.json` | Match the 102 five-root purchases with the original quota records. |

Some readers additionally take the public exact-certificate archive and
the directory containing `prices.json.gz`, `terms/summands.json` and the
six compressed term ledgers. The three-colour reader takes the article's
`anc/density4859.json.gz`. The optional historical comparison described in
`BALANCE_GRAM_REVIEW.md` needs a copy of the authors' archive from its
own distribution site. It is separate from the local replay of all 107
cut and Gram sums. No original cut columns need to be supplied.

These supplementary readers do not replace the Lean proof. They provide
independent re-evaluations of selected arithmetic, graph counts and branch
conditions, together with a check of the records from the formal build.

## Optional reconstruction steps

The four generators for the order-eight and three-colour tests write
files. Run them in a separate copy of the formal project, with that
copy as the working directory. For the order-eight tables, CERTIFICATES
is the path to the exact ZIP and SUPPLEMENT is the directory containing
the prices and six ledgers. The catalogue name used by the script is
a member of the distributed ZIP. The script needs no original project
folders. The remaining three commands use WITNESS, the path to the
three-colour article's density4859.json.gz. Regeneration in a separate
directory reproduced all 82 binary tables and 56 generated Lean
sources of that calculation byte for byte.

~~~sh
python -I -S -B emit_even.py CERTIFICATES SUPPLEMENT
python -I -S -B emit_colours.py WITNESS
python -I -S -B emit_colours_orbits.py
python -I -S -B emit_colours_signs.py
~~~

For the order-seven tables use emit_balance_gram.py without options
in the copy. Its development switch --historical uses a separate
unbundled lookup program. The supported reference comparison is
verify_balance_gram.py --formal FORMAL --reference ARCHIVE, where
ARCHIVE is the optional published archive specified in
BALANCE_GRAM_REVIEW.md. Omit --reference and its argument to run
the local identity checks alone.
