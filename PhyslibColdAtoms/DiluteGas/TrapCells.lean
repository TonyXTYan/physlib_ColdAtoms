/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.TrapWave

/-!
# A trapped gas in small cells

## Overview

With the condensate `Φ` taken out of the wave (`TrapWave`), the atoms move without a trap but with the
weight `∏ Φ²`. Space is divided into cells of side `ℓ`, small enough that `Φ` hardly changes across one of
them, and large enough to hold many atoms. The bound for a group of `n ≤ p` atoms in one cell,
`κ n(n-1)`, then holds with the weight as well, up to the factor `(min Φ²/max Φ²)ᵖ`.

A cell `z` may hold any number of atoms, so `n(n-1) ≥ (2k-1)n - k²` is used, with a number `k = k_z` that
can be chosen for each cell. The best choice is the number of atoms that the condensate has there. Far out
`k = 0`, and only the sign of the energy matters.

## Key results

* `tangent_ge` : any number of atoms, from groups of at most `p`.
* `weighted_group_ge` : a group in one cell, with the weight.
* `integral_shift_cells` : space as a union of cells.
* `trapped_ge` : **a bound for the energy of a trapped gas**, for every wave with compact support.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000), for the division into cells with a
  slowly varying density.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function
open ManyAtoms (Pos gradSq partialD)
open Scattering (ShortRange Space3)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ShortRange} {ℓ : ℝ}

/-! ## A. Any number of atoms from small groups -/

omit [Fintype ι] in
/-- If every group of `n ≤ p` atoms has at least `κ n(n-1)`, and groups only add energy to one another, then
any number `n` of atoms has at least `κ ((2k-1)n - k²)`, for every `k` with `2k ≤ p`. -/
lemma tangent_ge {D : Finset ι → ℝ} {κ k I : ℝ} (hκ : 0 ≤ κ) (hI : 0 ≤ I) {p : ℕ} (hp : 0 < p)
    (hkp : 2 * k ≤ p) {A₀ : Finset ι}
    (hadd : ∀ A B : Finset ι, Disjoint A B → D A + D B ≤ D (A ∪ B))
    (base : ∀ A ⊆ A₀, A.card ≤ p → κ * (A.card * (A.card - 1)) * I ≤ D A) :
    κ * ((2 * k - 1) * A₀.card - k ^ 2) * I ≤ D A₀ := by
  suffices h : ∀ n, ∀ A ⊆ A₀, A.card = n → κ * ((2 * k - 1) * A.card - k ^ 2) * I ≤ D A from
    h _ _ subset_rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA hn
    rcases le_or_gt n p with hnp | hnp
    · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ) hI)
        (base A hA (hn ▸ hnp))
      rw [hn]
      nlinarith [sq_nonneg ((n : ℝ) - k)]
    · obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (hn ▸ hnp.le : p ≤ A.card)
      have h1 := base B (hBA.trans hA) hB.le
      have hcard : (A \ B).card = n - p := by rw [card_sdiff_of_subset hBA, hn, hB]
      have h2 := ih (n - p) (by omega) (A \ B) (sdiff_subset.trans hA) hcard
      have h3 := hadd B (A \ B) disjoint_sdiff
      rw [union_sdiff_of_subset hBA] at h3
      refine le_trans ?_ ((add_le_add h1 h2).trans h3)
      rw [hn, hcard, hB, ← add_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ) hI
      rw [Nat.cast_sub hnp.le]
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
      nlinarith

/-! ## B. One cell -/

section Weighted

variable {Φ : Pos 3 → ℝ} (hΦ : ContDiff ℝ 1 Φ) (h0 : ∀ x, 0 < Φ x)

/-- The weight of the atoms outside of a group is a constant for the group. -/
lemma gradAt_others {F : (ι → Pos 3) → ℂ} (hF : ContDiff ℝ 1 F) {A : Finset ι} {i : ι} (hi : i ∈ A)
    (X : ι → Pos 3) :
    gradAt i (fun X => ((∏ k ∈ univ \ A, Φ (X k) : ℝ) : ℂ) * F X) X =
      (∏ k ∈ univ \ A, Φ (X k)) ^ 2 * gradAt i F X := by
  have h1 : ∀ y, ∏ k ∈ univ \ A, Φ (update X i y k) = ∏ k ∈ univ \ A, Φ (X k) := fun y =>
    prod_congr rfl fun k hk => by
      rw [update_of_ne]
      exact fun h => (mem_sdiff.1 hk).2 (h ▸ hi)
  rw [gradAt, gradAt]
  simp only [h1]
  have h2 : Differentiable ℝ fun y => F (update X i y) :=
    (hF.comp (contDiff_update 1 X i)).differentiable one_ne_zero
  rw [gradSq, gradSq, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [GrossPitaevskii.partialD_const_mul (h2 _), norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

include hΦ in
/-- **A group of atoms in one cell, with the weight `∏ Φ²` of all atoms.** The bound without the weight
holds up to the largest ratio of the weights of the group. -/
theorem weighted_group_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {d R : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) {F : (ι → Pos 3) → ℂ} (hF : IsWave S F)
    {t : ι → Pos 3} {A : Finset ι} {s : Pos 3} (hA : ∀ i ∈ A, t i = s) {κ m M : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m) (hmM : ∀ x, x - s ∈ cube ℓ → m ≤ Φ x ^ 2 ∧ Φ x ^ 2 ≤ M)
    (h : ∀ Y : (A → Pos 3) → ℂ, IsWave S Y → κ * ∫ Z in boxes A ℓ, ‖Y Z‖ ^ 2 ≤
      ∫ Z in boxes A ℓ, ∑ k, partDensity S d R Y k Z) :
    κ * (m / M) ^ A.card * ∫ X in region t ℓ, allIn Φ X ^ 2 * ‖F X‖ ^ 2 ≤
      ∫ X in region t ℓ, allIn Φ X ^ 2 * groupDensity S d R F A X := by
  set Q : (ι → Pos 3) → ℝ := fun X => ∏ k ∈ univ \ A, Φ (X k) with hQ
  have hQc : ContDiff ℝ 1 Q := contDiff_prod fun k _ => hΦ.comp (contDiff_apply ℝ (fun _ : ι => Pos 3) k)
  have hw : IsWave S fun X => (Q X : ℂ) * F X :=
    ⟨(Complex.ofRealCLM.contDiff.comp hQc).mul hF.contDiff, fun X i j hij hX => by
      rw [hF.core X i j hij hX, mul_zero]⟩
  have h1 := group_ge hU hd0 hd1 hw hA hκ h
  have e1 : ∀ X, ‖(Q X : ℂ) * F X‖ ^ 2 = Q X ^ 2 * ‖F X‖ ^ 2 := fun X => by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : ∀ X, groupDensity S d R (fun X => (Q X : ℂ) * F X) A X = Q X ^ 2 * groupDensity S d R F A X := fun X => by
    rw [groupDensity, groupDensity, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [gradAt_others hF.contDiff hi, mul_add, mul_sum, mul_left_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [e1]
    ring
  simp only [e1, e2] at h1
  have e3 : ∀ X, allIn Φ X ^ 2 = Q X ^ 2 * ∏ k ∈ A, Φ (X k) ^ 2 := fun X => by
    rw [prod_pow, ← mul_pow, hQ, allIn]
    simp only
    rw [prod_sdiff (subset_univ A)]
  have hP := measurableSet_region (ℓ := ℓ) t
  have hK := isCompact_region (ℓ := ℓ) t
  have hbd : ∀ X ∈ region t ℓ, m ^ A.card ≤ ∏ k ∈ A, Φ (X k) ^ 2 ∧ ∏ k ∈ A, Φ (X k) ^ 2 ≤ M ^ A.card :=
    fun X hX => by
      have h2 : ∀ k ∈ A, m ≤ Φ (X k) ^ 2 ∧ Φ (X k) ^ 2 ≤ M := fun k hk =>
        hmM _ (by rw [← hA k hk]; exact hX k)
      rw [← prod_const, ← prod_const]
      exact ⟨prod_le_prod₀ (fun _ _ => hm.le) fun k hk => (h2 k hk).1,
        prod_le_prod₀ (fun _ _ => sq_nonneg _) fun k hk => (h2 k hk).2⟩
  have cP : Continuous fun X : ι → Pos 3 => allIn Φ X ^ 2 := (contDiff_allIn hΦ).continuous.pow 2
  have cF : Continuous fun X => ‖F X‖ ^ 2 := hF.contDiff.continuous.norm.pow 2
  have cQ : Continuous fun X => Q X ^ 2 := hQc.continuous.pow 2
  have i1 : IntegrableOn (fun X => Q X ^ 2 * ‖F X‖ ^ 2) (region t ℓ) :=
    (cQ.mul cF).continuousOn.integrableOn_compact hK
  have i2 : IntegrableOn (fun X => allIn Φ X ^ 2 * ‖F X‖ ^ 2) (region t ℓ) :=
    (cP.mul cF).continuousOn.integrableOn_compact hK
  have i3 : IntegrableOn (fun X => Q X ^ 2 * groupDensity S d R F A X) (region t ℓ) :=
    (integrableOn_groupDensity (R := R) hF hd0 hd1 hK A).continuousOn_mul cQ.continuousOn hK
  have i4 : IntegrableOn (fun X => allIn Φ X ^ 2 * groupDensity S d R F A X) (region t ℓ) :=
    (integrableOn_groupDensity (R := R) hF hd0 hd1 hK A).continuousOn_mul cP.continuousOn hK
  rcases (region t ℓ).eq_empty_or_nonempty with hE | ⟨X₀, hX₀⟩
  · simp [hE]
  rcases A.eq_empty_or_nonempty with hAe | ⟨i₀, hi₀⟩
  · subst hAe
    simp only [card_empty, pow_zero, mul_one]
    have e4 : ∀ X, allIn Φ X ^ 2 = Q X ^ 2 := fun X => by rw [e3]; simp
    simp only [e4]
    exact h1
  have hM : 0 < M := by
    have h2 := hmM (X₀ i₀) (by rw [← hA i₀ hi₀]; exact hX₀ i₀)
    exact hm.trans_le (h2.1.trans h2.2)
  have h3 : m ^ A.card * ∫ X in region t ℓ, Q X ^ 2 * groupDensity S d R F A X ≤
      ∫ X in region t ℓ, allIn Φ X ^ 2 * groupDensity S d R F A X := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (i3.const_mul _) i4 hP fun X hX => ?_
    rw [e3]
    have h4 := mul_nonneg (sq_nonneg (Q X)) (groupDensity_nonneg hU hF (R := R) hd1 A X)
    have h5 := mul_le_mul_of_nonneg_right (hbd X hX).1 h4
    linarith
  have h4 : ∫ X in region t ℓ, allIn Φ X ^ 2 * ‖F X‖ ^ 2 ≤
      M ^ A.card * ∫ X in region t ℓ, Q X ^ 2 * ‖F X‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on i2 (i1.const_mul _) hP fun X hX => ?_
    rw [e3]
    have h4 := mul_nonneg (sq_nonneg (Q X)) (sq_nonneg ‖F X‖)
    have h5 := mul_le_mul_of_nonneg_right (hbd X hX).2 h4
    linarith
  calc κ * (m / M) ^ A.card * ∫ X in region t ℓ, allIn Φ X ^ 2 * ‖F X‖ ^ 2
      ≤ κ * (m / M) ^ A.card * (M ^ A.card * ∫ X in region t ℓ, Q X ^ 2 * ‖F X‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = m ^ A.card * (κ * ∫ X in region t ℓ, Q X ^ 2 * ‖F X‖ ^ 2) := by
        rw [div_pow]
        field_simp
    _ ≤ m ^ A.card * ∫ X in region t ℓ, Q X ^ 2 * groupDensity S d R F A X :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := h3

include hΦ in
/-- **Any number of atoms in one cell, with the weight.** -/
theorem weighted_cell_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {d R : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) {F : (ι → Pos 3) → ℂ} (hF : IsWave S F)
    {t : ι → Pos 3} {s : Pos 3} {κ k τ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) {p : ℕ} (hp : 0 < p) (hkp : 2 * k ≤ p)
    (hk : k = 0 ∨ ∃ m M : ℝ, 0 < m ∧ (∀ x, x - s ∈ cube ℓ → m ≤ Φ x ^ 2 ∧ Φ x ^ 2 ≤ M) ∧ τ ≤ (m / M) ^ p)
    (hτ : 0 ≤ τ)
    (h : ∀ A : Finset ι, A.card ≤ p → ∀ Y : (A → Pos 3) → ℂ, IsWave S Y →
      κ * (A.card * (A.card - 1)) * ∫ Z in boxes A ℓ, ‖Y Z‖ ^ 2 ≤
        ∫ Z in boxes A ℓ, ∑ i, partDensity S d R Y i Z) (A : Finset ι) (hA : ∀ i ∈ A, t i = s) :
    κ * τ * ((2 * k - 1) * A.card - k ^ 2) * ∫ X in region t ℓ, allIn Φ X ^ 2 * ‖F X‖ ^ 2 ≤
      ∫ X in region t ℓ, allIn Φ X ^ 2 * groupDensity S d R F A X := by
  have hK := isCompact_region (ℓ := ℓ) t
  have cP : Continuous fun X : ι → Pos 3 => allIn Φ X ^ 2 := (contDiff_allIn hΦ).continuous.pow 2
  have hI : 0 ≤ ∫ X in region t ℓ, allIn Φ X ^ 2 * ‖F X‖ ^ 2 := integral_nonneg fun X => by positivity
  have iD : ∀ B : Finset ι, IntegrableOn (fun X => allIn Φ X ^ 2 * groupDensity S d R F B X) (region t ℓ) :=
    fun B => (integrableOn_groupDensity (R := R) hF hd0 hd1 hK B).continuousOn_mul cP.continuousOn hK
  have hD0 : ∀ B : Finset ι, 0 ≤ ∫ X in region t ℓ, allIn Φ X ^ 2 * groupDensity S d R F B X := fun B =>
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (groupDensity_nonneg hU hF (R := R) hd1 B X)
  rcases hk with rfl | ⟨m, M, hm, hmM, hτM⟩
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_) hI)
      (hD0 A)
    have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    linarith
  · have hs := hmM s (by rw [sub_self]; exact fun a _ => ⟨le_rfl, hℓ⟩)
    have hM : 0 < M := hm.trans_le (hs.1.trans hs.2)
    have hr1 : m / M ≤ 1 := (div_le_one hM).2 (hs.1.trans hs.2)
    refine tangent_ge (D := fun B => ∫ X in region t ℓ, allIn Φ X ^ 2 * groupDensity S d R F B X)
      (by positivity) hI hp hkp (fun B C hBC => ?_) fun B hBA hB => ?_
    · rw [← integral_add (iD B) (iD C)]
      refine integral_mono ((iD B).add (iD C)) (iD _) fun X => ?_
      simp only
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (groupDensity_union hU hF (R := R) hd0 hBC X) (sq_nonneg _)
    · have hn : 0 ≤ (B.card : ℝ) * (B.card - 1) := by
        rcases Nat.eq_zero_or_pos B.card with h1 | h1
        · simp [h1]
        · have : (1 : ℝ) ≤ B.card := by exact_mod_cast h1
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hI) (weighted_group_ge hΦ hU hd0 hd1 hF
        (fun i hi => hA i (hBA hi)) (mul_nonneg hκ hn) hm hmM (h B hB))
      have h1 : τ ≤ (m / M) ^ B.card := hτM.trans (pow_le_pow_of_le_one (by positivity) hr1 hB)
      calc κ * τ * (B.card * (B.card - 1)) = κ * (B.card * (B.card - 1)) * τ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ hn)

end Weighted

/-! ## C. Space as a union of cells -/

/-- An integral over all positions, for a function that vanishes unless all atoms are in a large cube with
its corner at `-s₀`, is a sum over all ways to spread the atoms over the cells. -/
lemma integral_shift_cells (hℓ : 0 < ℓ) (M : ℕ) (s₀ : Pos 3) {g : (ι → Pos 3) → ℝ} (hg : Integrable g)
    (h0 : ∀ X, (∃ i, X i + s₀ ∉ cube (M * ℓ)) → g X = 0) :
    ∫ X, g X = ∑ c : ι → Fin 3 → Fin M, ∫ X in region (fun i => corner ℓ (c i) - s₀) ℓ, g X := by
  set σ : ι → Pos 3 := fun _ => -s₀ with hσ
  have h1 : Integrable fun X => g (X + σ) := hg.comp_add_right σ
  have h2 : ∀ X, X ∉ boxes ι (M * ℓ) → g (X + σ) = 0 := fun X hX => by
    refine h0 _ ?_
    simp only [boxes, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hX
    obtain ⟨i, hi⟩ := hX
    exact ⟨i, by simpa [hσ] using hi⟩
  rw [← integral_add_right_eq_self g σ, ← setIntegral_eq_integral_of_forall_compl_eq_zero h2,
    integral_boxes_cells hℓ M fun P _ => h1.integrableOn]
  refine sum_congr rfl fun c _ => ?_
  rw [← integral_indicator (measurableSet_region _), ← integral_indicator (measurableSet_region _),
    ← integral_add_right_eq_self ((region (fun i => corner ℓ (c i) - s₀) ℓ).indicator g) σ]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  have h3 : X + σ ∈ region (fun i => corner ℓ (c i) - s₀) ℓ ↔ X ∈ region (fun i => corner ℓ (c i)) ℓ := by
    refine forall_congr' fun i => ?_
    rw [show (X + σ) i - (corner ℓ (c i) - s₀) = X i - corner ℓ (c i) by
      rw [hσ, Pi.add_apply]; abel]
  simp only
  by_cases hX : X ∈ region (fun i => corner ℓ (c i)) ℓ
  · rw [Set.indicator_of_mem hX, Set.indicator_of_mem (h3.2 hX)]
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem fun h => hX (h3.1 h)]

/-! ## D. The trapped gas -/

/-- **A lower bound for the energy of a trapped gas**, in units of `ħ²/2m`, for every wave with compact
support and any number of atoms. For each cell `z` there is a number `k z` to choose: zero, or at most
`p/2` if `Φ²` hardly changes in the cell. The share `d` of the kinetic energy that the atoms have when
they are farther than `R` from all others comes on top of the bound. -/
theorem trapped_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {d R : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {Φ : Pos 3 → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (h0 : ∀ x, 0 < Φ x) {W : Pos 3 → ℝ} (hW : Continuous W) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ)
    (hc : HasCompactSupport Ψ) (hℓ : 0 < ℓ) {M : ℕ} {s₀ : Pos 3}
    (hs : ∀ X, (∃ i, X i + s₀ ∉ cube (M * ℓ)) → Ψ X = 0) {κ τ e : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) {p : ℕ}
    (hp : 0 < p) {k : (Fin 3 → Fin M) → ℝ} (hkp : ∀ z, 2 * k z ≤ p)
    (hk : ∀ z, k z = 0 ∨ ∃ m M' : ℝ, 0 < m ∧
      (∀ x, x - (corner ℓ z - s₀) ∈ cube ℓ → m ≤ Φ x ^ 2 ∧ Φ x ^ 2 ≤ M') ∧ τ ≤ (m / M') ^ p)
    (he : ∀ z x, x - (corner ℓ z - s₀) ∈ cube ℓ →
      e ≤ W x - lapR Φ x / Φ x + κ * τ * (2 * k z - 1))
    (h : ∀ A : Finset ι, A.card ≤ p → ∀ Y : (A → Pos 3) → ℂ, IsWave S Y →
      κ * (A.card * (A.card - 1)) * ∫ Z in boxes A ℓ, ‖Y Z‖ ^ 2 ≤
        ∫ Z in boxes A ℓ, ∑ i, partDensity S d R Y i Z) :
    (Fintype.card ι * e - κ * τ * ∑ z, k z ^ 2) * (∫ X, ‖Ψ X‖ ^ 2) +
        d * (∫ X, allIn Φ X ^ 2 * farDensity R (quot Φ Ψ) X) ≤
      ∫ X, ∑ i, (atomDensity S Ψ i X + W (X i) * ‖Ψ X‖ ^ 2) := by
  obtain ⟨i1, h1⟩ := integral_trapped_eq hΦ h0 hc hΨ hW
  have hF := isWave_quot hΦ h0 hΨ
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hq : Continuous fun x => W x - lapR Φ x / Φ x :=
    hW.sub ((continuous_lapR hΦ).div hΦ.continuous fun x => (h0 x).ne')
  have i2 : ∀ i : ι, Integrable fun X => (W (X i) - lapR Φ (X i) / Φ (X i)) * ‖Ψ X‖ ^ 2 := fun i =>
    integrable_weight hc (hq.comp (continuous_apply i)) hΨ.contDiff.continuous
  have i3 : Integrable fun X => ‖Ψ X‖ ^ 2 := by
    simpa using integrable_weight hc (continuous_const (y := (1 : ℝ))) hΨ.contDiff.continuous
  have i4 : Integrable fun X => ∑ i, (W (X i) - lapR Φ (X i) / Φ (X i)) * ‖Ψ X‖ ^ 2 :=
    integrable_finsetSum _ fun i _ => i2 i
  -- the kinetic energy far from all other atoms
  have cP : Continuous fun X : ι → Pos 3 => allIn Φ X ^ 2 := (contDiff_allIn hΦ1).continuous.pow 2
  have hpart0 : ∀ X, 0 ≤ ∑ i, partDensity S d R (quot Φ Ψ) i X := fun X =>
    sum_nonneg fun i _ => partDensity_nonneg hU hF hd1 R i X
  have hsplit := fun X => sum_atomDensity_eq (S := S) d R (quot Φ Ψ) X
  have i5 : Integrable fun X => allIn Φ X ^ 2 * ∑ i, partDensity S d R (quot Φ Ψ) i X := by
    refine i1.mono' (cP.measurable.mul (Finset.measurable_sum _ fun i _ =>
      measurable_partDensity hF.contDiff d R i)).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpart0 X)), hsplit]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hd0 (farDensity_nonneg R _ X))) (sq_nonneg _)
  have h6 : ∫ X, allIn Φ X ^ 2 * ∑ i, atomDensity S (quot Φ Ψ) i X =
      (∫ X, allIn Φ X ^ 2 * ∑ i, partDensity S d R (quot Φ Ψ) i X) +
        d * ∫ X, allIn Φ X ^ 2 * farDensity R (quot Φ Ψ) X := by
    have i6 : Integrable fun X => allIn Φ X ^ 2 * (d * farDensity R (quot Φ Ψ) X) :=
      (i1.sub i5).congr (ae_of_all _ fun X => by simp only [Pi.sub_apply, hsplit]; ring)
    rw [← integral_const_mul, ← integral_congr_ae (ae_of_all _ fun X => mul_left_comm (allIn Φ X ^ 2) d _),
      ← integral_add i5 i6]
    exact integral_congr_ae (ae_of_all _ fun X => by simp only [hsplit]; ring)
  -- the wave without the condensate vanishes outside of the large cube as well
  have z1 : ∀ X, (∃ i, X i + s₀ ∉ cube (M * ℓ)) →
      allIn Φ X ^ 2 * ∑ i, partDensity S d R (quot Φ Ψ) i X = 0 := by
    intro X hX
    have h2 : quot Φ Ψ =ᶠ[nhds X] fun _ => 0 := by
      have h3 : IsOpen {X : ι → Pos 3 | ∃ i, X i + s₀ ∉ cube (M * ℓ)} := by
        simp only [Set.ofPred_exists]
        exact isOpen_iUnion fun i => (isCompact_cube.isClosed.isOpen_compl).preimage
          (show Continuous fun X : ι → Pos 3 => X i + s₀ by fun_prop)
      filter_upwards [h3.mem_nhds hX] with Y hY
      rw [quot, hs Y hY, smul_zero]
    have h4 : fderiv ℝ (quot Φ Ψ) X = 0 := by rw [h2.fderiv_eq]; simp
    rw [sum_eq_zero, mul_zero]
    intro i _
    rw [partDensity, gradAt_eq hF.contDiff, h4, h2.self_of_nhds]
    simp
  have hsum : ∀ (c : ι → Fin 3 → Fin M) (f : (Fin 3 → Fin M) → ℝ),
      ∑ z, ((univ.filter fun i => c i = z).card : ℝ) * f z = ∑ i, f (c i) := fun c f => by
    rw [← sum_fiberwise univ c fun i => f (c i)]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
  rw [h1, h6, add_right_comm]
  refine add_le_add_left ?_ _
  rw [integral_shift_cells hℓ M s₀ i5 z1, integral_shift_cells hℓ M s₀ i4 fun X hX => by simp [hs X hX],
    integral_shift_cells hℓ M s₀ i3 fun X hX => by simp [hs X hX], mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  set t : ι → Pos 3 := fun i => corner ℓ (c i) - s₀ with ht
  have hK := isCompact_region (ℓ := ℓ) t
  have iD : ∀ B : Finset ι, IntegrableOn (fun X => allIn Φ X ^ 2 * groupDensity S d R (quot Φ Ψ) B X)
      (region t ℓ) := fun B => (integrableOn_groupDensity (R := R) hF hd0 hd1 hK B).continuousOn_mul cP.continuousOn hK
  -- the energy without the trap
  have h2 : ∀ z, κ * τ * ((2 * k z - 1) * (univ.filter fun i => c i = z).card - k z ^ 2) *
      ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 ≤
        ∫ X in region t ℓ, allIn Φ X ^ 2 * groupDensity S d R (quot Φ Ψ) (univ.filter fun i => c i = z) X :=
    fun z => by
      have h3 := weighted_cell_ge hΦ1 hU hd0 hd1 hF (t := t) (s := corner ℓ z - s₀) hκ hℓ.le hp (hkp z) (hk z) hτ h
        (univ.filter fun i => c i = z) fun i hi => by rw [ht]; simp only; rw [(mem_filter.1 hi).2]
      simpa only [allIn_sq_mul_norm_quot h0] using h3
  have h3 : κ * τ * (∑ i, (2 * k (c i) - 1) - ∑ z, k z ^ 2) * ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 ≤
      ∫ X in region t ℓ, allIn Φ X ^ 2 * ∑ i, partDensity S d R (quot Φ Ψ) i X := by
    calc _ = ∑ z, κ * τ * ((2 * k z - 1) * (univ.filter fun i => c i = z).card - k z ^ 2) *
          ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 := by
          rw [← hsum c fun z => 2 * k z - 1, ← sum_sub_distrib, mul_sum, sum_mul]
          exact sum_congr rfl fun z _ => by ring
      _ ≤ ∑ z, ∫ X in region t ℓ, allIn Φ X ^ 2 *
          groupDensity S d R (quot Φ Ψ) (univ.filter fun i => c i = z) X := sum_le_sum fun z _ => h2 z
      _ ≤ _ := by
          rw [← integral_finsetSum _ fun z _ => iD _]
          refine integral_mono (integrable_finsetSum _ fun z _ => iD _) i5.integrableOn fun X => ?_
          simp only [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_groupDensity_le hU hF hd0 c X) (sq_nonneg _)
  -- the potential that is left
  have h4 : (∑ i, (e - κ * τ * (2 * k (c i) - 1))) * ∫ X in region t ℓ, ‖Ψ X‖ ^ 2 ≤
      ∫ X in region t ℓ, ∑ i, (W (X i) - lapR Φ (X i) / Φ (X i)) * ‖Ψ X‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (i3.integrableOn.const_mul _) i4.integrableOn (measurableSet_region t)
      fun X hX => ?_
    rw [sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := he (c i) (X i) (hX i)
    linarith
  refine le_trans (le_of_eq ?_) (add_le_add h3 h4)
  have h5 : ∑ i, (e - κ * τ * (2 * k (c i) - 1)) =
      Fintype.card ι * e - κ * τ * ∑ i, (2 * k (c i) - 1) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [h5, ← add_mul]
  congr 1
  ring

end PhyslibColdAtoms.DiluteGas
