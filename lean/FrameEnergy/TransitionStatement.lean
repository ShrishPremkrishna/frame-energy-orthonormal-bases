import FrameEnergy.Statement

/-!
# The largest exponent for repeated bases, statements only

When `d` does not divide `N`, evenly repeated orthonormal bases minimize the `p`-frame energy exactly for the
exponents `p` up to some `p₀ < 2`.
-/

namespace FrameEnergy

open Finset

/-- Every evenly repeated orthonormal basis has the least `p`-frame energy among all families of `N` unit
vectors in `ℝ^d`. Evenly repeated bases exist when `m < d` and `N = k d + m`. -/
def RepeatedBasesMinimize (d N k : ℕ) (p : ℝ) : Prop :=
  ∀ w : Fin N → EuclideanSpace ℝ (Fin d), IsRepeatedBasis k w →
    ∀ v : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ‖v i‖ = 1) →
      ∑ i, ∑ j, |inner ℝ (w i) (w j)| ^ p ≤ ∑ i, ∑ j, |inner ℝ (v i) (v j)| ^ p

/-- The transition for real vectors. -/
def RealTransitionTheorem : Prop :=
  ∀ d k m N : ℕ, 0 < m → m < d → 1 ≤ k → N = k * d + m →
    ∃ p₀ : ℝ, 2 * k / (k + 1) ≤ p₀ ∧ p₀ < 2 ∧ (∃ w : Fin N → EuclideanSpace ℝ (Fin d), IsRepeatedBasis k w) ∧
      ∀ p : ℝ, 0 < p → (RepeatedBasesMinimize d N k p ↔ p ≤ p₀)

/-- The same property over `𝕜`, the real or the complex numbers. -/
def RepeatedBasesMinimizeOver (𝕜 : Type) [RCLike 𝕜] (d N k : ℕ) (p : ℝ) : Prop :=
  ∀ w : Fin N → EuclideanSpace 𝕜 (Fin d), IsRepeatedBasisOver 𝕜 k w →
    ∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) →
      ∑ i, ∑ j, ‖(inner 𝕜 (w i) (w j) : 𝕜)‖ ^ p ≤ ∑ i, ∑ j, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ p

/-- The transition for vectors over the real or the complex numbers. -/
def VectorTransitionTheorem (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ d k m N : ℕ, 0 < m → m < d → 1 ≤ k → N = k * d + m →
    ∃ p₀ : ℝ, 2 * k / (k + 1) ≤ p₀ ∧ p₀ < 2 ∧
      (∃ w : Fin N → EuclideanSpace 𝕜 (Fin d), IsRepeatedBasisOver 𝕜 k w) ∧
      ∀ p : ℝ, 0 < p → (RepeatedBasesMinimizeOver 𝕜 d N k p ↔ p ≤ p₀)

end FrameEnergy
