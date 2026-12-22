import FrameEnergy.Main
import FrameEnergy.TransitionStatement

/-!
# The largest exponent for repeated bases

At `p = 2` a repeated basis is not optimal: replace two copies of one basis vector by two vectors that lean
towards a basis vector used less often.
-/

namespace FrameEnergy

open Finset

variable {𝕜 : Type} [RCLike 𝕜] {d k m N : ℕ}

/-- A double sum, with two indices split off. -/
lemma sum_split {ι : Type*} [Fintype ι] [DecidableEq ι] {i₁ i₂ : ι} (h : i₁ ≠ i₂) (G : ι → ι → ℝ) :
    ∑ i, ∑ j, G i j = G i₁ i₁ + G i₁ i₂ + G i₂ i₁ + G i₂ i₂ +
      ∑ j ∈ (univ.erase i₁).erase i₂, (G i₁ j + G i₂ j + G j i₁ + G j i₂) +
      ∑ i ∈ (univ.erase i₁).erase i₂, ∑ j ∈ (univ.erase i₁).erase i₂, G i j := by
  have h2 : i₂ ∈ (univ : Finset ι).erase i₁ := mem_erase.2 ⟨h.symm, mem_univ _⟩
  have hs : ∀ u : ι → ℝ, ∑ i, u i = u i₁ + (u i₂ + ∑ i ∈ (univ.erase i₁).erase i₂, u i) := fun u => by
    rw [add_sum_erase _ _ h2, add_sum_erase _ _ (mem_univ _)]
  rw [hs]
  simp only [hs (G i₁), hs (G i₂), fun i => hs (G i), sum_add_distrib]
  ring

/-- Unit vectors with less energy at `p = 2` than a repeated basis. -/
theorem exists_better (hm0 : 0 < m) (hm : m < d) (hk : 1 ≤ k) (hN : N = k * d + m) :
    ∃ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) ∧ energy (2 : ℝ) v < basisEnergy d k m := by
  classical
  obtain ⟨w, -, b, f, c, hc, hf⟩ := exists_repeated (𝕜 := 𝕜) hm hN
  have hcount := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (f := f) (t := univ)
    fun _ _ => mem_coe.2 (mem_univ _)
  rw [card_univ, Fintype.card_fin] at hcount
  -- a basis vector used `k` times and one used `k + 1` times
  obtain ⟨a₁, ha₁⟩ : ∃ a, #(univ.filter fun i => f i = a) = k := by
    by_contra hcon
    push Not at hcon
    have : ∀ a ∈ (univ : Finset (Fin d)), #(univ.filter fun i => f i = a) = k + 1 := fun a _ =>
      (hf a).resolve_left (hcon a)
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hcount
    nlinarith
  obtain ⟨a₂, ha₂⟩ : ∃ a, #(univ.filter fun i => f i = a) = k + 1 := by
    by_contra hcon
    push Not at hcon
    have : ∀ a ∈ (univ : Finset (Fin d)), #(univ.filter fun i => f i = a) = k := fun a _ =>
      (hf a).resolve_right (hcon a)
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hcount
    nlinarith
  have ha : a₁ ≠ a₂ := fun h => by rw [h, ha₂] at ha₁; omega
  obtain ⟨i₁, h₁, i₂, h₂, h12⟩ := one_lt_card.1 (show 1 < #(univ.filter fun i => f i = a₂) by omega)
  have h₁ := (mem_filter.1 h₁).2
  have h₂ := (mem_filter.1 h₂).2
  set s : ℝ := Real.sqrt 3 / 2
  have hs : s ^ 2 = 3 / 4 := by simp only [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  -- the two new vectors
  let lean : ℝ → EuclideanSpace 𝕜 (Fin d) := fun t => ((s : ℝ) : 𝕜) • b a₂ + ((t : ℝ) : 𝕜) • b a₁
  let v : Fin N → EuclideanSpace 𝕜 (Fin d) := fun i =>
    if i = i₁ then lean (1 / 2) else if i = i₂ then lean (-(1 / 2)) else b (f i)
  have hb : ∀ a a', (inner 𝕜 (b a) (b a') : 𝕜) = if a = a' then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal
  have hlean : ∀ t u, (inner 𝕜 (lean t) (lean u) : 𝕜) = ((s ^ 2 + t * u : ℝ) : 𝕜) := by
    intro t u
    simp only [lean, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hb, RCLike.conj_ofReal,
      ha, ha.symm, ite_true, ite_false]
    push_cast; ring
  have hleanb : ∀ t a, ‖(inner 𝕜 (lean t) (b a) : 𝕜)‖ ^ 2 =
      (if a = a₂ then s ^ 2 else 0) + if a = a₁ then t ^ 2 else 0 := by
    intro t a
    simp only [lean, inner_add_left, inner_smul_left, hb, RCLike.conj_ofReal]
    by_cases h1 : a = a₂
    · subst h1
      simp only [ite_true, ha, ha.symm, ite_false, mul_one, mul_zero, add_zero, RCLike.norm_ofReal, sq_abs]
    · by_cases h2 : a = a₁
      · subst h2
        simp only [ite_true, h1, Ne.symm h1, ite_false, mul_one, mul_zero, zero_add, RCLike.norm_ofReal, sq_abs]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hv1 : v i₁ = lean (1 / 2) := by simp [v]
  have hv2 : v i₂ = lean (-(1 / 2)) := by simp [v, h12.symm]
  set r := (univ.erase i₁).erase i₂
  have hvr : ∀ i ∈ r, v i = b (f i) := by
    intro i hi
    obtain ⟨h3, h4⟩ := mem_erase.1 hi
    simp [v, h3, (mem_erase.1 h4).1]
  have hunit : ∀ i, ‖v i‖ = 1 := by
    have hl : ∀ t, t ^ 2 = 1 / 4 → ‖lean t‖ = 1 := by
      intro t ht
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (lean t)
      rw [hlean, ← sq, hs, ht] at h3
      have h4 : ‖lean t‖ ^ 2 = 1 := by
        have : ((3 / 4 + 1 / 4 : ℝ) : 𝕜) = ((‖lean t‖ ^ 2 : ℝ) : 𝕜) := by rw [h3]; push_cast; rfl
        rw [← RCLike.ofReal_inj.1 this]; norm_num
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
    intro i
    by_cases h3 : i = i₁
    · rw [h3, hv1]; exact hl _ (by norm_num)
    · by_cases h4 : i = i₂
      · rw [h4, hv2]; exact hl _ (by norm_num)
      · rw [hvr i (mem_erase.2 ⟨h4, mem_erase.2 ⟨h3, mem_univ _⟩⟩)]; exact b.orthonormal.1 _
  refine ⟨v, hunit, ?_⟩
  -- compare with the repeated basis
  let u : Fin N → EuclideanSpace 𝕜 (Fin d) := fun i => b (f i)
  have hu : energy (2 : ℝ) u = basisEnergy d k m :=
    energy_repeated hN two_pos ⟨b, f, fun _ => 1, fun i => ⟨norm_one, (one_smul _ _).symm⟩, hf⟩
  rw [← hu]
  unfold energy
  simp only [Real.rpow_two]
  rw [sum_split h12, sum_split h12]
  have hsymm : ∀ x y : EuclideanSpace 𝕜 (Fin d), ‖(inner 𝕜 x y : 𝕜)‖ = ‖(inner 𝕜 y x : 𝕜)‖ :=
    fun x y => norm_inner_symm x y
  have hrest : ∑ i ∈ r, ∑ j ∈ r, ‖(inner 𝕜 (v i) (v j) : 𝕜)‖ ^ 2 =
      ∑ i ∈ r, ∑ j ∈ r, ‖(inner 𝕜 (u i) (u j) : 𝕜)‖ ^ 2 :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hvr i hi, hvr j hj]
  rw [hrest]
  -- how often the two basis vectors occur among the other indices
  have hn2 : ∑ j ∈ r, (if f j = a₂ then (1 : ℝ) else 0) = k - 1 := by
    have h3 : ∑ j, (if f j = a₂ then (1 : ℝ) else 0) = k + 1 := by
      rw [sum_boole, ha₂]; push_cast; ring
    rw [← add_sum_erase _ _ (mem_univ i₁), ← add_sum_erase _ _ (mem_erase.2 ⟨h12.symm, mem_univ i₂⟩),
      ite_eq_left h₁, ite_eq_left h₂] at h3
    linarith
  have hn1 : ∑ j ∈ r, (if f j = a₁ then (1 : ℝ) else 0) = k := by
    have h3 : ∑ j, (if f j = a₁ then (1 : ℝ) else 0) = k := by rw [sum_boole, ha₁]
    rw [← add_sum_erase _ _ (mem_univ i₁), ← add_sum_erase _ _ (mem_erase.2 ⟨h12.symm, mem_univ i₂⟩),
      ite_eq_right (by rw [h₁]; exact ha.symm), ite_eq_right (by rw [h₂]; exact ha.symm)] at h3
    linarith
  have hcross : ∑ j ∈ r, (‖(inner 𝕜 (v i₁) (v j) : 𝕜)‖ ^ 2 + ‖(inner 𝕜 (v i₂) (v j) : 𝕜)‖ ^ 2 +
      ‖(inner 𝕜 (v j) (v i₁) : 𝕜)‖ ^ 2 + ‖(inner 𝕜 (v j) (v i₂) : 𝕜)‖ ^ 2) = 3 * (k - 1) + k := by
    have h3 : ∀ j ∈ r, ‖(inner 𝕜 (v i₁) (v j) : 𝕜)‖ ^ 2 + ‖(inner 𝕜 (v i₂) (v j) : 𝕜)‖ ^ 2 +
        ‖(inner 𝕜 (v j) (v i₁) : 𝕜)‖ ^ 2 + ‖(inner 𝕜 (v j) (v i₂) : 𝕜)‖ ^ 2 =
        3 * (if f j = a₂ then 1 else 0) + if f j = a₁ then 1 else 0 := by
      intro j hj
      rw [hsymm (v j) (v i₁), hsymm (v j) (v i₂), hvr j hj, hv1, hv2, hleanb, hleanb, hs]
      split_ifs <;> norm_num
    rw [sum_congr rfl h3, sum_add_distrib, ← mul_sum, hn2, hn1]
  have hcross' : ∑ j ∈ r, (‖(inner 𝕜 (u i₁) (u j) : 𝕜)‖ ^ 2 + ‖(inner 𝕜 (u i₂) (u j) : 𝕜)‖ ^ 2 +
      ‖(inner 𝕜 (u j) (u i₁) : 𝕜)‖ ^ 2 + ‖(inner 𝕜 (u j) (u i₂) : 𝕜)‖ ^ 2) = 4 * (k - 1) := by
    have h3 : ∀ j ∈ r, ‖(inner 𝕜 (u i₁) (u j) : 𝕜)‖ ^ 2 + ‖(inner 𝕜 (u i₂) (u j) : 𝕜)‖ ^ 2 +
        ‖(inner 𝕜 (u j) (u i₁) : 𝕜)‖ ^ 2 + ‖(inner 𝕜 (u j) (u i₂) : 𝕜)‖ ^ 2 =
        4 * (if f j = a₂ then 1 else 0) := by
      intro j _
      rw [hsymm (u j) (u i₁), hsymm (u j) (u i₂)]
      simp only [u, h₁, h₂, hb]
      by_cases h4 : f j = a₂
      · simp only [h4, ite_true, norm_one]; norm_num
      · simp only [h4, Ne.symm h4, ite_false, norm_zero]; norm_num
    rw [sum_congr rfl h3, ← mul_sum, hn2]
  rw [hcross, hcross', hv1, hv2]
  have e1 : ∀ t t' : ℝ, ‖(inner 𝕜 (lean t) (lean t') : 𝕜)‖ ^ 2 = (3 / 4 + t * t') ^ 2 := by
    intro t t'; rw [hlean, RCLike.norm_ofReal, sq_abs, hs]
  have e2 : ∀ i i', f i = a₂ → f i' = a₂ → ‖(inner 𝕜 (u i) (u i') : 𝕜)‖ ^ 2 = 1 := by
    intro i i' h3 h4; simp [u, h3, h4]
  rw [e1, e1, e1, e1, e2 _ _ h₁ h₁, e2 _ _ h₁ h₂, e2 _ _ h₂ h₁, e2 _ _ h₂ h₂]
  norm_num
  linarith

lemma energy_anti {v : Fin N → EuclideanSpace 𝕜 (Fin d)} (hv : ∀ i, ‖v i‖ = 1) {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) : energy q v ≤ energy p v := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) ?_ hp.le hpq
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hv, hv, one_mul]

lemma energy_continuousAt (v : Fin N → EuclideanSpace 𝕜 (Fin d)) {p : ℝ} (hp : 0 < p) :
    ContinuousAt (fun q => energy q v) p := by
  unfold energy
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact Real.continuousAt_const_rpow' hp.ne'

theorem vectorTransitionTheorem : VectorTransitionTheorem 𝕜 := by
  intro d k m N hm0 hm hk hN
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set P : Set ℝ := {p | 0 < p ∧ ∀ v : Fin N → EuclideanSpace 𝕜 (Fin d), (∀ i, ‖v i‖ = 1) →
    basisEnergy d k m ≤ energy p v}
  have hpos : (0 : ℝ) < 2 * k / (k + 1) := by positivity
  have hmem : 2 * (k : ℝ) / (k + 1) ∈ P := ⟨hpos, fun v hv => (vector_core hk hN hpos le_rfl hv).1⟩
  obtain ⟨v₀, hv₀, hbetter⟩ := exists_better (𝕜 := 𝕜) hm0 hm hk hN
  -- some exponent below two already fails
  obtain ⟨q, hq0, hq2, hq⟩ : ∃ q : ℝ, 0 < q ∧ q < 2 ∧ energy q v₀ < basisEnergy d k m := by
    have h1 := (energy_continuousAt v₀ (show (0 : ℝ) < 2 by norm_num)).eventually_lt_const hbetter
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨2 - min (δ / 2) 1, ?_, ?_, hball ?_⟩
    · linarith [min_le_right (δ / 2) 1]
    · linarith [lt_min (half_pos hδ) one_pos]
    · rw [Real.dist_eq, show 2 - min (δ / 2) 1 - 2 = -min (δ / 2) 1 by ring, abs_neg,
        abs_of_pos (lt_min (half_pos hδ) one_pos)]
      linarith [min_le_left (δ / 2) 1]
  have hbd : ∀ p ∈ P, p ≤ q := by
    intro p hp
    by_contra hcon
    push Not at hcon
    linarith [hp.2 v₀ hv₀, energy_anti hv₀ hq0 hcon.le]
  have hbdd : BddAbove P := ⟨q, hbd⟩
  set p₀ := sSup P
  have hp₀ : 2 * (k : ℝ) / (k + 1) ≤ p₀ := le_csSup hbdd hmem
  have hp₀pos : 0 < p₀ := hpos.trans_le hp₀
  -- the set is closed
  have hmem₀ : p₀ ∈ P := by
    refine ⟨hp₀pos, fun v hv => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((energy_continuousAt v hp₀pos).eventually_lt_const hcon)
    obtain ⟨p, hp, hlt⟩ := exists_lt_of_lt_csSup ⟨_, hmem⟩ (show p₀ - δ < p₀ by linarith)
    have hle : p ≤ p₀ := le_csSup hbdd hp
    have := hball (show dist p p₀ < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [hp.2 v hv]
  obtain ⟨w₀, -, hw₀⟩ := exists_repeated (𝕜 := 𝕜) hm hN
  refine ⟨p₀, hp₀, (csSup_le ⟨_, hmem⟩ hbd).trans_lt hq2, ⟨w₀, hw₀⟩, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine le_csSup hbdd ⟨hp, fun v hv => ?_⟩
    rw [← energy_repeated hN hp hw₀]
    exact h w₀ hw₀ v hv
  · intro w hw v hv
    have h1 := energy_repeated hN hp hw
    unfold energy at h1
    rw [h1]
    exact (hmem₀.2 v hv).trans (energy_anti hv hp h)

theorem realTransitionTheorem : RealTransitionTheorem := by
  intro d k m N hm0 hm hk hN
  obtain ⟨p₀, h1, h2, ⟨w, hw⟩, h3⟩ := vectorTransitionTheorem (𝕜 := ℝ) d k m N hm0 hm hk hN
  refine ⟨p₀, h1, h2, ⟨w, (isRepeatedBasis_iff w).1 hw⟩, fun p hp => ?_⟩
  rw [← h3 p hp]
  unfold RepeatedBasesMinimize RepeatedBasesMinimizeOver
  refine forall_congr' fun w => ?_
  rw [isRepeatedBasis_iff]
  rfl

end FrameEnergy
