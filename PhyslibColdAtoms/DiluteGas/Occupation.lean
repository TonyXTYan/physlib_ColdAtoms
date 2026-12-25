/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.OneAtomTrap

/-!
# The number of atoms in a state

## Overview

For a wave `Ψ` of `n + 1` atoms, the mean number of atoms in the state `φ` is `⟨φ|γ|φ⟩`, where `γ` is the density matrix
of one atom. This file defines it and bounds the number of atoms outside of the condensate by three parts: the atoms
far out in the trap, the kinetic energy relative to the condensate of the atoms that are farther than `R` from all others,
and a small multiple of all of that kinetic energy.

## Idea

Fix all atoms but one. The wave of that atom is bounded by `one_atom_stretched_le`, with the balls of radius `R` about
the others as the hole. Then integrate over the others and add up.

## Key results

* `occupation` : the mean number of atoms in a state.
* `integral_insert` : an integral over all atoms, one of them first.
* `outside_le` : **the number of atoms outside of the condensate.**
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open Scattering (ShortRange)
open scoped Topology ENNReal

variable {n : ℕ}

/-! ## A. The number of atoms in a state -/

/-- **The mean number of atoms in the state `φ`** when `n + 1` atoms have the wave `Ψ`:
`⟨φ|γ|φ⟩ = ∑ᵢ ∫ |∫ φ̄(x) Ψ(…, x, …) dx|²`, with `x` in place `i` and the integral over all other atoms outside.
Here `γ` is the density matrix of one atom, with the trace `n + 1`. -/
noncomputable def occupation (φ : Pos 3 → ℂ) (Ψ : (Fin (n + 1) → Pos 3) → ℂ) : ℝ :=
  ∑ i : Fin (n + 1), ∫ Y : Fin n → Pos 3, ‖∫ x, starRingEnd ℂ (φ x) * Ψ (i.insertNth x Y)‖ ^ 2

/-- The state `φ` in a trap that is larger by the factor `L`: `L^(-3/2) φ(x/L)`. -/
noncomputable def largeState (φ : Pos 3 → ℝ) (L : ℝ) (x : Pos 3) : ℝ := (√(L ^ 3))⁻¹ * φ (L⁻¹ • x)

lemma largeState_sq {L : ℝ} (hL : 0 < L) (φ : Pos 3 → ℝ) (x : Pos 3) :
    largeState φ L x ^ 2 = (L ^ 3)⁻¹ * φ (L⁻¹ • x) ^ 2 := by
  rw [largeState, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]

lemma integral_largeState {L : ℝ} (hL : 0 < L) {φ : Pos 3 → ℝ} (hn : ∫ x, φ x ^ 2 = 1) :
    ∫ x, largeState φ L x ^ 2 = 1 := by
  simp only [largeState_sq hL]
  rw [integral_const_mul, integral_stretch (fun x => φ x ^ 2) hL, hn, mul_one,
    inv_mul_cancel₀ (by positivity : L ^ 3 ≠ 0)]

/-- An integral over all atoms, with atom `i` first. -/
lemma integral_insert (i : Fin (n + 1)) {G : (Fin (n + 1) → Pos 3) → ℝ} (hG : Integrable G) :
    Integrable (fun Y : Fin n → Pos 3 => ∫ x, G (i.insertNth x Y)) ∧
      ∫ Y : Fin n → Pos 3, ∫ x, G (i.insertNth x Y) = ∫ X, G X := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Pos 3) i).symm
  have h1 : Integrable (fun z : Pos 3 × (Fin n → Pos 3) => G (i.insertNth z.1 z.2)) (volume.prod volume) :=
    (hmp.integrable_comp hG.aestronglyMeasurable).2 hG
  refine ⟨h1.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ h1]
  exact hmp.integral_comp' G

/-! ## B. The weight of the other atoms -/

lemma contDiff_insert (i : Fin (n + 1)) (Y : Fin n → Pos 3) :
    ContDiff ℝ 1 fun y : Pos 3 => (i.insertNth y Y : Fin (n + 1) → Pos 3) := by
  refine contDiff_pi.2 fun j => ?_
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, h⟩
  · subst h; simpa using contDiff_fun_id
  · subst h; simpa using contDiff_const

lemma allIn_insert (Φ : Pos 3 → ℝ) (i : Fin (n + 1)) (x : Pos 3) (Y : Fin n → Pos 3) :
    allIn Φ (i.insertNth x Y) = Φ x * ∏ j, Φ (Y j) := by
  rw [allIn, Fin.prod_univ_succAbove _ i]
  simp

lemma gradSq_real_smul {f : Pos 3 → ℂ} {x : Pos 3} (hf : DifferentiableAt ℝ f x) (r : ℝ) :
    gradSq (fun y => r • f y) x = r ^ 2 * gradSq f x := by
  simp only [gradSq, partialD]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [fderiv_fun_const_smul hf, _root_.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The kinetic energy of atom `i` relative to the condensate does not see the weight of the others. -/
lemma allIn_mul_gradAt_insert {Φ : Pos 3 → ℝ} (hΦ : ContDiff ℝ 1 Φ) (h0 : ∀ x, 0 < Φ x)
    {Ψ : (Fin (n + 1) → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (i : Fin (n + 1)) (x : Pos 3) (Y : Fin n → Pos 3) :
    allIn Φ (i.insertNth x Y) ^ 2 * gradAt i (quot Φ Ψ) (i.insertNth x Y) =
      Φ x ^ 2 * gradSq (fun y => (Φ y)⁻¹ • Ψ (i.insertNth y Y)) x := by
  set A := ∏ j, Φ (Y j) with hA
  have hA0 : 0 < A := prod_pos fun _ _ => h0 _
  have hd : Differentiable ℝ fun y => (Φ y)⁻¹ • Ψ (i.insertNth y Y) :=
    ((hΦ.inv fun x => (h0 x).ne').smul (hΨ.comp (contDiff_insert i Y))).differentiable one_ne_zero
  have e1 : (fun y => quot Φ Ψ (update (i.insertNth x Y) i y)) =
      fun y => A⁻¹ • ((Φ y)⁻¹ • Ψ (i.insertNth y Y)) := by
    ext y
    rw [Fin.update_insertNth, quot, allIn_insert, ← hA, mul_inv, mul_comm, mul_smul]
  rw [gradAt, e1, Fin.insertNth_apply_same, gradSq_real_smul (hd x), allIn_insert, ← hA]
  field_simp

/-! ## C. The volume of small balls -/

lemma integral_ball_le {R : ℝ} (hR : 0 ≤ R) (y : Pos 3) :
    Integrable ({x : Pos 3 | eucl (x - y) < R}.indicator fun _ => (1 : ℝ)) ∧
      ∫ x, {x : Pos 3 | eucl (x - y) < R}.indicator (fun _ => (1 : ℝ)) x ≤ (2 * R) ^ 3 := by
  have hm : MeasurableSet {x : Pos 3 | eucl (x - y) < R} :=
    measurableSet_lt (continuous_eucl.comp (by fun_prop)).measurable measurable_const
  have hsub : {x : Pos 3 | eucl (x - y) < R} ⊆ Set.univ.pi fun a => Set.Icc (y a - R) (y a + R) := by
    intro x hx a _
    have h1 : |x a - y a| ≤ eucl (x - y) := by
      refine abs_le_of_sq_le_sq ?_ (eucl_nonneg _)
      rw [eucl_sq]
      exact single_le_sum (f := fun a => (x - y) a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
    have h2 := abs_le.1 (h1.trans (le_of_lt hx))
    constructor <;> linarith [h2.1, h2.2]
  have hv : volume (Set.univ.pi fun a => Set.Icc (y a - R) (y a + R)) = ENNReal.ofReal ((2 * R) ^ 3) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Icc]
    rw [ENNReal.ofReal_pow (by positivity)]
    simp [show ∀ a, y a + R - (y a - R) = 2 * R from fun a => by ring]
  have hfin : volume {x : Pos 3 | eucl (x - y) < R} ≤ ENNReal.ofReal ((2 * R) ^ 3) := (measure_mono hsub).trans_eq hv
  refine ⟨(integrable_indicator_iff hm).2 (integrableOn_const (hfin.trans_lt ENNReal.ofReal_lt_top).ne), ?_⟩
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfin

/-- The balls about the other atoms have a volume of at most `n (2R)³`. -/
lemma integral_share_le {R : ℝ} (hR : 0 ≤ R) (J : Finset (Fin (n + 1))) (X : Fin (n + 1) → Pos 3) (P : Set (Pos 3)) :
    ∫ x in P, share 1 R J X x ≤ J.card * (2 * R) ^ 3 := by
  have h1 : ∀ x, share 1 R J X x ≤ ∑ j ∈ J, {x : Pos 3 | eucl (x - X j) < R}.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    have h0 : ∀ j ∈ J, 0 ≤ {x : Pos 3 | eucl (x - X j) < R}.indicator (fun _ => (1 : ℝ)) x := fun j _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
    unfold share
    split_ifs with h
    · obtain ⟨j, hj, hj2⟩ := h
      refine le_trans (le_of_eq ?_) (single_le_sum h0 hj)
      rw [Set.indicator_of_mem (s := {x : Pos 3 | eucl (x - X j) < R}) hj2]
    · rw [sub_self]; exact sum_nonneg h0
  have i1 : Integrable fun x => ∑ j ∈ J, {x : Pos 3 | eucl (x - X j) < R}.indicator (fun _ => (1 : ℝ)) x :=
    integrable_finsetSum _ fun j _ => (integral_ball_le hR (X j)).1
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => share_nonneg le_rfl _ _ _ _) i1.integrableOn
    (ae_of_all _ h1)).trans ?_
  refine (setIntegral_le_integral i1 (ae_of_all _ fun x => sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x)).trans ?_
  rw [integral_finsetSum _ fun j _ => (integral_ball_le hR (X j)).1, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun j _ => (integral_ball_le hR (X j)).2

/-! ## D. Atoms outside of the state -/

lemma share_congr (d R : ℝ) {ι : Type*} {J : Finset ι} {y z : ι → Pos 3} (h : ∀ j ∈ J, y j = z j) (x : Pos 3) :
    share d R J y x = share d R J z x := by
  classical
  unfold share
  exact ite_congr (propext (exists_congr fun j => and_congr_right fun hj => by rw [h j hj])) (fun _ => rfl)
    fun _ => rfl

lemma measurable_share (d R : ℝ) {ι : Type*} (J : Finset ι) (y : ι → Pos 3) : Measurable (share d R J y) := by
  classical
  unfold share
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {x : Pos 3 | ∃ j ∈ J, eucl (x - y j) < R} = ⋃ j ∈ J, {x | eucl (x - y j) < R} := by
    ext x; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ =>
    measurableSet_lt (continuous_eucl.comp (by fun_prop)).measurable measurable_const

lemma compactSupport_insert {Ψ : (Fin (n + 1) → Pos 3) → ℂ} (hc : HasCompactSupport Ψ) (i : Fin (n + 1))
    (Y : Fin n → Pos 3) : HasCompactSupport fun x => Ψ (i.insertNth x Y) := by
  refine HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image (continuous_apply i)) fun x hx => ?_
  exact ⟨i.insertNth x Y, subset_tsupport _ hx, by simp⟩

/-- The number of atoms in a state, for one place `i`, as an integrable function of the other atoms. -/
lemma integrable_part {χ : Pos 3 → ℝ} (hχ : Continuous χ) (hn2 : Integrable fun x => χ x ^ 2)
    (hn : ∫ x, χ x ^ 2 = 1) {Ψ : (Fin (n + 1) → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (i : Fin (n + 1)) : Integrable fun Y : Fin n → Pos 3 => ‖∫ x, χ x • Ψ (i.insertNth x Y)‖ ^ 2 := by
  have i1 : Integrable fun X => ‖Ψ X‖ ^ 2 := by
    simpa using integrable_weight hc (continuous_const (y := (1 : ℝ))) hΨ.continuous
  have hcont : Continuous fun z : (Fin n → Pos 3) × Pos 3 => χ z.2 • Ψ (i.insertNth z.2 z.1) := by
    refine (hχ.comp continuous_snd).smul (hΨ.continuous.comp ?_)
    refine continuous_pi fun j => ?_
    rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, h⟩
    · subst h; simpa using continuous_snd
    · subst h
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply k).comp continuous_fst
  have m1 : StronglyMeasurable fun Y : Fin n → Pos 3 => ∫ x, χ x • Ψ (i.insertNth x Y) :=
    hcont.stronglyMeasurable.integral_prod_right
  refine (integral_insert i i1).1.mono' (m1.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun Y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact part_le hχ hn2 hn (hΨ.comp (contDiff_insert i Y)).continuous (compactSupport_insert hc i Y)

lemma integral_comb {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ : α → ℝ} (h1 : Integrable f₁ μ)
    (h2 : Integrable f₂ μ) (h3 : Integrable f₃ μ) (h4 : Integrable f₄ μ) (a c l p q : ℝ) :
    Integrable (fun y => 2 * f₂ y + a * f₁ y + c * (l * (p * f₃ y + q * f₄ y))) μ ∧
      ∫ y, (2 * f₂ y + a * f₁ y + c * (l * (p * f₃ y + q * f₄ y))) ∂μ =
        2 * (∫ y, f₂ y ∂μ) + a * (∫ y, f₁ y ∂μ) + c * (l * (p * (∫ y, f₃ y ∂μ) + q * ∫ y, f₄ y ∂μ)) := by
  have i1 : Integrable (fun y => 2 * f₂ y + a * f₁ y) μ := (h2.const_mul 2).add (h1.const_mul a)
  have i2 : Integrable (fun y => p * f₃ y + q * f₄ y) μ := (h3.const_mul p).add (h4.const_mul q)
  have i3 : Integrable (fun y => c * (l * (p * f₃ y + q * f₄ y))) μ := (i2.const_mul l).const_mul c
  refine ⟨i1.add i3, ?_⟩
  rw [integral_add i1 i3, integral_add (h2.const_mul 2) (h1.const_mul a), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add (h3.const_mul p) (h4.const_mul q), integral_const_mul,
    integral_const_mul]

/-- **The atoms outside of the condensate**, for the atom in place `i`. -/
theorem place_le {φ : Pos 3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hpos : ∀ x, 0 < φ x)
    (hn2 : Integrable fun x => φ x ^ 2) (hn : ∫ x, φ x ^ 2 = 1) {h v B b τ : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
    {s₀ : Pos 3} (hb : 0 < b) (hB : ∀ x, φ x ^ 2 ≤ B) (hbK : ∀ x, x + s₀ ∈ cube (M * h) → b ≤ φ x ^ 2)
    (hτ : ∫ x in {x | x + s₀ ∉ cube (M * h)}, φ x ^ 2 ≤ τ) (hτ2 : τ ≤ 1 / 2) {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRv : n * (2 * R) ^ 3 ≤ L ^ 3 * v) {Ψ : (Fin (n + 1) → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
    (hc : HasCompactSupport Ψ) (i : Fin (n + 1)) {G : (Fin (n + 1) → Pos 3) → ℝ}
    (hG : G = fun X => allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X) :
    (∫ X, ‖Ψ X‖ ^ 2) - (∫ Y : Fin n → Pos 3, ‖∫ x, largeState φ L x • Ψ (i.insertNth x Y)‖ ^ 2) ≤
      2 * (∫ X, {X : Fin (n + 1) → Pos 3 | L⁻¹ • X i + s₀ ∉ cube (M * h)}.indicator (fun X => ‖Ψ X‖ ^ 2) X) +
        8 * τ * (∫ X, ‖Ψ X‖ ^ 2) + 5 * (B / b) * (L ^ 2 *
        (6 * (M * h) ^ 5 / h ^ 3 * (∫ X, (1 - share 1 R (univ.erase i) X (X i)) * G X) +
          (6 * (M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) * ∫ X, G X)) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hΦ : ContDiff ℝ 2 fun x => φ (L⁻¹ • x) := hφ.comp (contDiff_const_smul L⁻¹)
  have hΦ0 : ∀ x, 0 < φ (L⁻¹ • x) := fun x => hpos _
  have hKm : MeasurableSet {X : Fin (n + 1) → Pos 3 | L⁻¹ • X i + s₀ ∉ cube (M * h)} :=
    (show Measurable fun X : Fin (n + 1) → Pos 3 => L⁻¹ • X i + s₀ by fun_prop) measurableSet_cube.compl
  have i1 : Integrable fun X => ‖Ψ X‖ ^ 2 := by
    simpa using integrable_weight hc (continuous_const (y := (1 : ℝ))) hΨ.continuous
  have i2 := i1.indicator hKm
  have i4 : Integrable G := by rw [hG]; exact (integral_gradAt_eq hΦ hΦ0 hΨ hc i).1
  have i3 : Integrable fun X => (1 - share 1 R (univ.erase i) X (X i)) * G X :=
    i4.bdd_mul (c := 1) ((measurable_share_at 1 R _ i).const_sub 1).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (share_le zero_le_one _ _ _ _))]
      linarith [share_nonneg le_rfl R (univ.erase i) X (X i)])
  obtain ⟨j1, e1⟩ := integral_insert i i1
  obtain ⟨j2, e2⟩ := integral_insert i i2
  obtain ⟨j3, e3⟩ := integral_insert i i3
  obtain ⟨j4, e4⟩ := integral_insert i i4
  have hχ : Continuous (largeState φ L) := continuous_const.mul (hφ.continuous.comp (continuous_const_smul L⁻¹))
  have hχ2 : Integrable fun x => largeState φ L x ^ 2 := by
    simp only [largeState_sq hL]
    exact (hn2.comp_smul (inv_ne_zero hL.ne')).const_mul _
  have j5 := integrable_part hχ hχ2 (integral_largeState hL hn) hΨ hc i
  rw [← e1, ← e2, ← e3, ← e4, ← integral_sub j1 j5]
  have hY : ∀ Y : Fin n → Pos 3, (∫ x, ‖Ψ (i.insertNth x Y)‖ ^ 2) -
      ‖∫ x, largeState φ L x • Ψ (i.insertNth x Y)‖ ^ 2 ≤
      2 * (∫ x, {X : Fin (n + 1) → Pos 3 | L⁻¹ • X i + s₀ ∉ cube (M * h)}.indicator (fun X => ‖Ψ X‖ ^ 2)
        (i.insertNth x Y)) + 8 * τ * (∫ x, ‖Ψ (i.insertNth x Y)‖ ^ 2) + 5 * (B / b) * (L ^ 2 *
        (6 * (M * h) ^ 5 / h ^ 3 * (∫ x, (1 - share 1 R (univ.erase i) (i.insertNth x Y)
          ((i.insertNth x Y : Fin (n + 1) → Pos 3) i)) * G (i.insertNth x Y)) +
          (6 * (M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) * ∫ x, G (i.insertNth x Y))) := fun Y => by
    have hsh : ∀ x : Pos 3, share 1 R (univ.erase i) (i.insertNth x Y) x =
        share 1 R (univ.erase i) (i.insertNth (0 : Pos 3) Y) x := fun x => by
      refine share_congr _ _ (fun j hj => ?_) x
      obtain ⟨k, hk⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left (ne_of_mem_erase hj)
      rw [hk]; simp
    have key := one_atom_stretched_le hφ1 hpos hn2 hn hh hM (v := v) hb hB hbK hτ hτ2 hL
      (measurable_share 1 R (univ.erase i) (i.insertNth (0 : Pos 3) Y)) (fun x => share_nonneg le_rfl _ _ _ _)
      (fun x => share_le zero_le_one _ _ _ _)
      ((integral_share_le hR _ _ _).trans (by
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel]; exact hRv))
      (hΨ.comp (contDiff_insert i Y)) (compactSupport_insert hc i Y)
    have e5 : ‖∫ x, largeState φ L x • Ψ (i.insertNth x Y)‖ ^ 2 =
        (L ^ 3)⁻¹ * ‖∫ x, φ (L⁻¹ • x) • Ψ (i.insertNth x Y)‖ ^ 2 := by
      simp only [largeState, mul_smul]
      rw [integral_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
    have e6 : ∫ x, {X : Fin (n + 1) → Pos 3 | L⁻¹ • X i + s₀ ∉ cube (M * h)}.indicator (fun X => ‖Ψ X‖ ^ 2)
        (i.insertNth x Y) = ∫ x in {x | L⁻¹ • x + s₀ ∉ cube (M * h)}, ‖Ψ (i.insertNth x Y)‖ ^ 2 := by
      have hm : MeasurableSet {x : Pos 3 | L⁻¹ • x + s₀ ∉ cube (M * h)} :=
        (show Measurable fun x : Pos 3 => L⁻¹ • x + s₀ by fun_prop) measurableSet_cube.compl
      rw [← integral_indicator hm]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hx : (i.insertNth x Y : Fin (n + 1) → Pos 3) i = x := Fin.insertNth_apply_same _ _ _
      by_cases hP : L⁻¹ • x + s₀ ∉ cube (M * h)
      · rw [Set.indicator_of_mem (s := {x : Pos 3 | L⁻¹ • x + s₀ ∉ cube (M * h)}) hP]
        exact Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hx]; exact hP) _
      · rw [Set.indicator_of_notMem (s := {x : Pos 3 | L⁻¹ • x + s₀ ∉ cube (M * h)}) hP]
        exact Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hx]; exact hP) _
    have e7 : ∀ x, G (i.insertNth x Y) =
        φ (L⁻¹ • x) ^ 2 * gradSq (fun y => (φ (L⁻¹ • y))⁻¹ • Ψ (i.insertNth y Y)) x := fun x => by
      rw [hG]
      exact allIn_mul_gradAt_insert (hΦ.of_le (by norm_num)) hΦ0 hΨ i x Y
    rw [e5, e6]
    simp only [Fin.insertNth_apply_same, hsh, e7]
    exact key
  obtain ⟨k1, k2⟩ := integral_comb j1 j2 j3 j4 (8 * τ) (5 * (B / b)) (L ^ 2) (6 * (M * h) ^ 5 / h ^ 3)
    (6 * (M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2)
  rw [← k2]
  exact integral_mono (j1.sub j5) k1 hY

/-- **The atoms outside of the condensate**: all atoms. -/
theorem outside_le {φ : Pos 3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hpos : ∀ x, 0 < φ x)
    (hn2 : Integrable fun x => φ x ^ 2) (hn : ∫ x, φ x ^ 2 = 1) {h v B b τ : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
    {s₀ : Pos 3} (hb : 0 < b) (hB : ∀ x, φ x ^ 2 ≤ B) (hbK : ∀ x, x + s₀ ∈ cube (M * h) → b ≤ φ x ^ 2)
    (hτ : ∫ x in {x | x + s₀ ∉ cube (M * h)}, φ x ^ 2 ≤ τ) (hτ2 : τ ≤ 1 / 2) {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRv : n * (2 * R) ^ 3 ≤ L ^ 3 * v) {Ψ : (Fin (n + 1) → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
    (hc : HasCompactSupport Ψ) :
    (n + 1) * (∫ X, ‖Ψ X‖ ^ 2) - occupation (fun x => (largeState φ L x : ℂ)) Ψ ≤
      2 * (∑ i, ∫ X, {X : Fin (n + 1) → Pos 3 | L⁻¹ • X i + s₀ ∉ cube (M * h)}.indicator (fun X => ‖Ψ X‖ ^ 2) X) +
        8 * τ * ((n + 1) * ∫ X, ‖Ψ X‖ ^ 2) + 5 * (B / b) * (L ^ 2 *
        (6 * (M * h) ^ 5 / h ^ 3 *
          (∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * farDensity R (quot (fun x => φ (L⁻¹ • x)) Ψ) X) +
          (6 * (M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) *
            ∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * ∑ i, gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X)) := by
  have hΦ : ContDiff ℝ 2 fun x => φ (L⁻¹ • x) := hφ.comp (contDiff_const_smul L⁻¹)
  have i4 : ∀ i, Integrable fun X => allIn (fun x => φ (L⁻¹ • x)) X ^ 2 *
      gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X := fun i =>
    (integral_gradAt_eq hΦ (fun x => hpos _) hΨ hc i).1
  have i3 : ∀ i, Integrable fun X => (1 - share 1 R (univ.erase i) X (X i)) * (allIn (fun x => φ (L⁻¹ • x)) X ^ 2 *
      gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X) := fun i =>
    (i4 i).bdd_mul (c := 1) ((measurable_share_at 1 R _ i).const_sub 1).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (share_le zero_le_one _ _ _ _))]
      linarith [share_nonneg le_rfl R (univ.erase i) X (X i)])
  have h1 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (n + 1)))) =>
    place_le hφ hpos hn2 hn hh hM hb hB hbK hτ hτ2 hL hR hRv hΨ hc i rfl
  have e1 : occupation (fun x => (largeState φ L x : ℂ)) Ψ =
      ∑ i : Fin (n + 1), ∫ Y : Fin n → Pos 3, ‖∫ x, largeState φ L x • Ψ (i.insertNth x Y)‖ ^ 2 := by
    simp only [occupation, Complex.conj_ofReal, Complex.real_smul]
  have e2 : ∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * farDensity R (quot (fun x => φ (L⁻¹ • x)) Ψ) X =
      ∑ i, ∫ X, (1 - share 1 R (univ.erase i) X (X i)) * (allIn (fun x => φ (L⁻¹ • x)) X ^ 2 *
        gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X) := by
    rw [← integral_finsetSum _ fun i _ => i3 i]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [farDensity, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have e3 : ∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * ∑ i, gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X =
      ∑ i, ∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X := by
    simp only [mul_sum]
    exact integral_finsetSum _ fun i _ => i4 i
  rw [e1, e2, e3]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h1
  exact h1

end PhyslibColdAtoms.DiluteGas
