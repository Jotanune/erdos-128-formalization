# Reconstructing the integer summands

[Español](README.es.md) · [Data dictionary](terms/summands.json) · [Archive reproduction](../reproduction.json)

These additional audit files concern the strict $23/1000$ bound for weighted triangle-free graphs. All calculations are deterministic. No solver, network access or third-party library is needed. The scripts use one process at a time for the arithmetic. The observer uses CPython 3.12's monitoring interface. The reference interpreter was CPython 3.12.10, 64-bit, with assertions enabled.

First check the external SHA-256 manifest. Extract `erdos128-23-1000-certificates.zip` in full into a clean directory, denoted below by `ROOT`. Within that directory run `python -I -S -B verify.py`. This reproduces the mathematical readers. The supplementary scripts are outside the archive. From this directory use the following commands, replacing `ROOT` by the actual path and choosing fresh output paths outside the extraction.

~~~sh
python -I -S -B price_inventory.py ROOT --compare prices.json.gz
python -I -S -B verify_terms.py ROOT
python -I -S -B inverse_nine.py ROOT
python -I -S -B challenge_replay.py ROOT new-scratch
python -I -S -B collect_terms.py ROOT new-terms
python -I -S -B verify_terms.py ROOT new-terms
~~~

The first two commands check the index and its arithmetic. The next two perform additional tests. The last two recreate every vector from the scientific inputs and check its identity with the reference. The manifest binds both compressed bytes and the uncompressed stream for each reference vector file. Different compression libraries can give different compressed bytes. A new export must match the uncompressed stream exactly.

## Signed arithmetic

The six files `terms/A.jsonl.gz` to `terms/F.jsonl.gz` contain one UTF-8 compact JSON object per line, terminated by LF. Positions and indices start at zero. Each row has an integral vector `v`, with gcd of its entries equal to one, and a signed scalar `num/den` in lowest terms with positive denominator. For node $j$ and host $i$ the stored coordinate is $k=410j+i$. The hosts are ordered by the `catalogue` array in `CODEX_NATIVE_RESEARCH/density/S43/replay.json` in the archive. There are three nodes in A and B and two in C through F. Every coordinate occurs, including zero padding.

For each program begin with the zero array. Apply exactly the following update to **each row and coordinate**, using arbitrary precision integers and mathematical floor division.

~~~python
upper[k] -= (-10**30 * num * v[k]) // den
~~~

The scalar already includes the fee. Do not multiply by it again. Round upward even on negative entries before adding. A common row may involve several nodes, whose coefficients belong to one physical inequality. Distinct slots occupy disjoint coordinates. The grouping therefore preserves the reader's separate roundings. The resulting array must agree at all 5,740 coordinates across the six programs. The field `table_sha256` hashes the two-dimensional array in compact JSON, with no trailing newline. The file hash and the pointer to the table are in `checks/check_join.json` in the certificate archive. They may refer to a larger receipt.

| Type in `kind` | Count | Interpretation |
|---|---:|---|
| `price` | 10,951 | `id` indexes `programs[p].prices` in the decompressed `prices.json.gz`, in program order A through F. The scalar is $\mathrm{fee}/(10^{14}\Vert v\Vert_\infty)$. |
| `guard` | 1,078 | `node` and `id` index a nonnegative guard and fee in a basis. The same norm convention applies. |
| `gram` | 672 | Each block combines its squares before rounding. `squares` counts the factor rows and `factor_sha256` identifies their compact JSON array. The block divisors before reduction are $8!\,10^{20}$. |
| `link` | 304 | `node` and `id` index the signed coefficient linking two consecutive Bernstein nodes. The factor $10^{-18}$ and the interval normalisation are included. |
| `objective` | 3 | The signed density term is $-e/28$ for A and $e/28$ for D and E. Here $e$ counts the host edges. The other three objectives are zero. |

Thus 13,008 lines include 23,660 squares already grouped into Gram blocks. They count arithmetic contributions, with transfers and repetitions. The counts are unrelated to the number of mathematical theorems.

The source index uses RFC 6901 JSON pointers after gzip decompression. For example, `programs[1].prices[3079]` identifies the common nine-position price of B. File digests are computed on the original bytes. Record digests use sorted compact JSON in UTF-8. Objects prefixed by `source_` can precede contraction or placement. The final primitive vectors in `terms/` include these operations. The exact coefficient is `num/den` in each exported line.

## Additional checks and their limits

The exporter observes the inputs of the terminal addition functions of readers 5, 26, 8, 18, 7 and 1, in that order. It reads the 52 additional central rows directly from the six receipt banks of reader 19. It leaves the reader sources unchanged. The exporter also reconstructs all guard and link vectors from six-position types by enumerating the pairs deleted from each host. The second checker reads the grouped arrays independently of the observer, checks the factors and prices against the source index and sums with integer quotient and remainder. The latter checker alone does not establish that the graph satisfies a physical inequality.

The nine-position test works backwards from the two flags. It extends every compatible tail pair by all triangle-free cross edges. The historical reader starts from the host. For a root type $T$ of order $k$, the two distinct labelling counts of the tails are $u,v$. A completed host $H$ contributes multiplicity
\[
  \frac{k!}{|\operatorname{Aut}T|}uv\,|\operatorname{Aut}H|
\]
with a factor of two for different flags when unordered flag pairs are used. The order and identification of the roots are common to both tails. The catalogue and quotient isomorphism routines come from the separate census in the archive. The test reconstructs 15,176 residuals and 17,220 coordinates in fourteen western rows. Its expected output is [here](inverse.sample.json). Results for a single `--root-size` give partial checks only.

The negative controls deliberately run the verifier with disabled assertions and with altered files in a **new scratch directory**. Each invalid input must be rejected. The script also checks a zero-weight example and the original stored diagnostics for a changed physical slope and withdrawn prices. Reader 16 independently reruns the slope test. The scope of these checks is limited to the specified data. They imply neither uniqueness nor optimality of the proof. The written arguments and the external partition theorems remain part of the proof. The export can support a separate formal verification, but adds no claim about which obligations are proved in Lean.

