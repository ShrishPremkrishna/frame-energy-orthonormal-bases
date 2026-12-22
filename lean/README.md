# Lean proof: repeated orthonormal bases minimize `p`-frame energies

Lean 4 and Mathlib v4.37.0-rc2. Everything stated in [Statement.lean](FrameEnergy/Statement.lean) and [TransitionStatement.lean](FrameEnergy/TransitionStatement.lean) is proved. Throughout, `N = k d + m` with `0 ≤ m < d` and `k ≥ 1`, and `0 < p ≤ 2 k / (k + 1)`. The energy is the sum of `|⟨v i, v j⟩| ^ p` over all ordered pairs, the pairs with `i = j` included.

| Lean theorem | Says |
| --- | --- |
| `realTheorem` | The energy of `N` unit vectors in `ℝ^d` is at least `m (k + 1)² + (d - m) k²`. Equality holds exactly when the vectors are, up to signs, the vectors of an orthonormal basis, each taken `k` or `k + 1` times. The value is attained |
| `vectorTheorem` | The same over the real or the complex numbers, with factors of absolute value one in place of signs |
| `firstPowerTheorem` | The bound for `p = 1` and all `N ≥ d` |
| `matrixTheorem` | The bound for every real or complex `N × N` matrix of rank at most `d` with ones on the diagonal and entries of absolute value at most one |
| `posSemidefTheorem` | The bound for positive semidefinite matrices of rank at most `d` with ones on the diagonal |
| `realTransitionTheorem` | For `0 < m < d` there is `p₀` with `2 k / (k + 1) ≤ p₀ < 2` such that, for every `p > 0`, the evenly repeated orthonormal bases minimize the energy over all families of `N` unit vectors in `ℝ^d` if and only if `p ≤ p₀` |
| `vectorTransitionTheorem` | The same over the real or the complex numbers. The number `p₀` may depend on the field |

The cases of equality are proved for unit vectors, not for general matrices. Quaternionic vectors are not covered.

## What to read

The two statement files have definitions only. Each was written before the proofs of its theorems and has not changed since.

## What is trusted

The definitions in the two statement files, the Lean kernel and Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

## Files

| File | Contents |
| --- | --- |
| `Rows` | One row: concavity and the inequality between the arithmetic and the geometric mean |
| `Rank` | The reciprocals of the squared norms add up to at most the rank |
| `Bound` | The bound for matrices |
| `Main` | Unit vectors, equality and the extremal configuration |
| `Transition` | Better vectors at `p = 2`, and the largest exponent |
| `Audit` | Statements and axioms |

## Check

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

This is a clean build with warnings as errors, a comparison with [audit.txt](audit.txt) and a second pass through the kernel. Without a prebuilt Mathlib use `lake exe cache get && lake build`.

AI systems wrote this proof. No person has checked it. The code is under the [MIT license](LICENSE).
