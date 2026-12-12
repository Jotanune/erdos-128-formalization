# Selection profiles and the density-dependent reserve

12 December 2026. This is the author's proof record for an independent reviewer. The first compilation receipts for the 22 modules accompanying this note cover 109.29 seconds on one thread. The slowest module took 9.874 seconds. The Lean source hashes, object hashes, compiler versions and literal axiom outputs appear in `receipts.json`.

In `L128.Curve.profiles` the heavy and light weights need only sum pointwise to the original weight. They need not have disjoint supports. The imbalance is nonnegative. The graph is finite, simple and triangle-free. The no-cheap-half premise is the contradictory assumption at $23/1000$. Under this assumption the theorem provides the heavy deletion estimate, the two lower profiles, their linked inequality and the additional light bound at density at least $59/200$. The light estimates use a separately stated selection law with expected cost $8a^3/(27M)$ when each edge counts once. The heavy estimate and its deletion chain do not. This premise is a mathematical dependency even when it does not appear in the axiom output.

The selection law itself is proved by `L128.Curve.selected` from the external finite unweighted partition theorems alone. The entry points with that exact premise are `L128.Curve.profile_partitions` and `L128.Curve.Reserve.Scope.quota_partitions`.

The heavy profile starts with four pieces and uses a chain of seven proven extensions. `Curve.Improve` derives the physical improvement by deleting a neighbourhood or a fraction of it. `Curve.Cubic` and `Curve.Slices` provide interpolation, sign and domain tests. `Curve.Chain` permits each extension to use only earlier pieces. `Curve.Witnesses` checks all 75 whole-removal intervals, the seven partial-removal tests and closed coverage of $[0,1]$ in the kernel. `Curve.LightTest` tests the resulting lower envelopes. The two extra rational bisections needed to certify the Bernstein controls are part of the proof data. To regenerate this file, from the formal distribution run `python -I -S -B emit_curve.py EXTRACTED_CERTIFICATES`. The source distribution already includes the generated file.

`L128.Curve.Reserve.gain` is a separate theorem. It needs no selection input. It applies to all nonnegative real weights of positive mass, including zero sites, and all fractions in $[0,1]$. Its finite law has exact mass at every outcome and the prescribed expectation at each site. The bound is $M^2(q^2r-G(q,r))/2$ in single-edge units. `Curve.Maximise` maximizes a continuous polynomial jointly with a scalar in $[0,1]$. This proves the claimed first-order inequality by finite differences and handles the origin without division. `Curve.Frame` selects an active site. The proof in `Curve.FirstChoice` uses a shared supporting quadratic, so that neither zero residual density nor the zero variance factor requires cancellation. The other branch in `Curve.SecondChoice` uses monotonicity of a harmonic expression including both axes. `Curve.Combine` and `Curve.Gain` mix conditional lotteries and induct on the number of positive sites.

The marked-field consequences are `Scope.signs`, `Scope.savings`, `Scope.lower`, `Scope.schur`, `Scope.retained` and `Scope.quota_forms` in this same namespace. They use normalized weights, density at most $3197/10000$ and the contradictory threshold premise. Any zero-energy marked subweight is allowed. Each orientation can be chosen separately. The quota forms use the sharpened selection law at $4/27$ and have a separate unconditional route at $3/16$. `heavy_square`, `light_square` and `left_square` prove the linked and rational-profile factors. The correspondence of these general inequalities with specific coefficients in a program is a separate verification step.

To check these sources and their dependencies using the main instructions, run `bash replay.sh Curve.Main`. The literal outputs include

```text
'L128.Curve.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.profile_partitions' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.Reserve.Scope.quota_partitions' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.profiles' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.Reserve.gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.Reserve.Scope.schur' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.Reserve.Scope.retained' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.Reserve.Scope.quota_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
```
