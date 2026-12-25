/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.TrapExample

/-!
# Waves of bounded energy in a trap have a limit

## Overview

Take a sequence of one-atom waves with at most one atom, whose kinetic and potential energies are bounded, in a
trap `w ≥ 0` that grows at infinity. Then a subsequence converges in the mean square and at almost every point.

## Idea

The trap keeps all but `ε` of the atom in a large cube. Divide this cube into small cells. In each cell the wave
differs from its mean by at most the cell size times its slope, and so the means over finitely many cells fix
the wave up to `ε`. The means are bounded, and so finitely many values cover them.

## Key results

* `integral_sq_cells_le` : `∫φ²` over a cube from the means over its cells and the slope.
* `exists_limit_wave` : **a subsequence converges.**

## References

* E. H. Lieb, M. Loss, *Analysis*, 2nd ed. (2001), chapters 8 and 11.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open scoped Topology ENNReal

/-- The squared slope `|∇ψ|²` of a real wave. -/
noncomputable def slopeSq (ψ : Pos 3 → ℝ) (x : Pos 3) : ℝ := ∑ a, (fderiv ℝ ψ x (Pi.single a 1)) ^ 2

lemma slopeSq_nonneg (ψ : Pos 3 → ℝ) (x : Pos 3) : 0 ≤ slopeSq ψ x := sum_nonneg fun _ _ => sq_nonneg _

lemma gradSq_eq_slopeSq {ψ : Pos 3 → ℝ} (hψ : Differentiable ℝ ψ) (x : Pos 3) :
    gradSq (fun y => (ψ y : ℂ)) x = slopeSq ψ x :=
  sum_congr rfl fun a _ => by rw [partialD_ofReal (hψ x), Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma continuous_slopeSq {ψ : Pos 3 → ℝ} (hψ : ContDiff ℝ 1 ψ) : Continuous (slopeSq ψ) :=
  continuous_finsetSum _ fun _ _ => ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2

lemma compactSupport_slopeSq {ψ : Pos 3 → ℝ} (hc : HasCompactSupport ψ) : HasCompactSupport (slopeSq ψ) :=
  (hc.fderiv ℝ).mono fun x hx => by
    simp only [mem_support] at hx ⊢
    exact fun h => hx (sum_eq_zero fun a _ => by rw [h]; simp)

lemma integrable_slopeSq {ψ : Pos 3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (slopeSq ψ) := (continuous_slopeSq hψ).integrable_of_hasCompactSupport (compactSupport_slopeSq hc)

/-! ## A. One cell -/

lemma integral_cubeUnif {ℓ : ℝ} (hℓ : 0 < ℓ) (g : Pos 3 → ℝ) :
    ∫ x, g x ∂cubeUnif ℓ = (ℓ ^ 3)⁻¹ * ∫ x in cube ℓ, g x := by
  rw [cubeUnif_eq hℓ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- The mean and the slope bound a wave in a cell. -/
lemma integral_sq_cell_le {ℓ : ℝ} (hℓ : 0 < ℓ) {ψ : Pos 3 → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in cube ℓ, ψ x ^ 2 ≤ (ℓ ^ 3)⁻¹ * (∫ x in cube ℓ, ψ x) ^ 2 + ℓ ^ 2 / 2 * ∫ x in cube ℓ, slopeSq ψ x := by
  have h := cube_gap_one hℓ (Complex.ofRealCLM.contDiff.comp hψ)
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    gradSq_eq_slopeSq (hψ.differentiable one_ne_zero), integral_complex_ofReal, integral_cubeUnif hℓ] at h
  have h3 : 0 < ℓ ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_left h h3.le
  rw [mul_inv_cancel_left₀ h3.ne'] at h1
  refine h1.trans_eq ?_
  field_simp

/-- The mean is bounded by the number of atoms in the cell. -/
lemma sq_integral_cell_le {ℓ : ℝ} (hℓ : 0 < ℓ) {ψ : Pos 3 → ℝ} (hψ : Continuous ψ) :
    (∫ x in cube ℓ, ψ x) ^ 2 ≤ ℓ ^ 3 * ∫ x in cube ℓ, ψ x ^ 2 := by
  set A := ∫ x in cube ℓ, ψ x with hA
  have h3 : 0 < ℓ ^ 3 := by positivity
  have hv : volume.real (cube ℓ) = ℓ ^ 3 := by
    rw [Measure.real, cube, volume_pi_pi]
    simp [Real.volume_Icc, ENNReal.toReal_pow, ENNReal.toReal_ofReal hℓ.le]
  have i1 : IntegrableOn ψ (cube ℓ) := hψ.continuousOn.integrableOn_compact isCompact_cube
  have i2 : IntegrableOn (fun x => ψ x ^ 2) (cube ℓ) := (hψ.pow 2).continuousOn.integrableOn_compact isCompact_cube
  have i3 : IntegrableOn (fun _ => (A / ℓ ^ 3) ^ 2) (cube ℓ) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_cube
  have i4 : IntegrableOn (fun x => 2 * (A / ℓ ^ 3) * ψ x) (cube ℓ) := i1.const_mul _
  have i5 : IntegrableOn (fun x => ψ x ^ 2 - 2 * (A / ℓ ^ 3) * ψ x) (cube ℓ) := i2.sub i4
  have h : 0 ≤ ∫ x in cube ℓ, (ψ x ^ 2 - 2 * (A / ℓ ^ 3) * ψ x + (A / ℓ ^ 3) ^ 2) :=
    integral_nonneg fun x => by
      have := sq_nonneg (ψ x - A / ℓ ^ 3)
      simp only [Pi.zero_apply]
      nlinarith
  rw [integral_add i5 i3, integral_sub i2 i4, integral_const_mul, setIntegral_const, hv, ← hA, smul_eq_mul] at h
  have e : 2 * (A / ℓ ^ 3) * A - ℓ ^ 3 * (A / ℓ ^ 3) ^ 2 = A ^ 2 / ℓ ^ 3 := by
    field_simp
    ring
  have h1 : A ^ 2 / ℓ ^ 3 ≤ ∫ x in cube ℓ, ψ x ^ 2 := by linarith
  rwa [div_le_iff₀' h3] at h1

/-! ## B. A cube of cells -/

/-- An integral over a large cube is a sum over its cells. -/
lemma integral_cube_cells {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) {g : Pos 3 → ℝ} (hg : Continuous g) :
    ∫ x in cube (M * ℓ), g x = ∑ q : Fin 3 → Fin M, ∫ y in cube ℓ, g (y + corner ℓ q) := by
  have h0 : ∀ s : Set (Pos 3), ∫ X in {X : Unit → Pos 3 | X () ∈ s}, g (X ()) = ∫ x in s, g x := fun s =>
    (volume_preserving_funUnique Unit (Pos 3)).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique Unit (Pos 3)).measurableEmbedding g s
  have h1 := integral_boxes_cells (ι := Unit) hℓ M (g := fun X => g (X ()))
    fun P hP => (hg.comp (continuous_apply ())).continuousOn.integrableOn_compact hP
  have e1 : boxes Unit (M * ℓ) = {X : Unit → Pos 3 | X () ∈ cube (M * ℓ)} := by
    ext X
    simp only [boxes, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
    exact ⟨fun h => h (), fun h _ => h⟩
  have e2 : ∀ c : Unit → Fin 3 → Fin M, region (fun i => corner ℓ (c i)) ℓ =
      {X : Unit → Pos 3 | X () ∈ (fun x => x - corner ℓ (c ())) ⁻¹' cube ℓ} := fun c => by
    ext X
    simp only [region, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h => h (), fun h _ => h⟩
  rw [e1, h0] at h1
  simp only [e2, h0] at h1
  rw [h1, ← (Equiv.funUnique Unit (Fin 3 → Fin M)).sum_comp]
  refine sum_congr rfl fun c _ => ?_
  have h2 := (measurePreserving_add_right (volume : Measure (Pos 3)) (corner ℓ (c ()))).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) g ((fun x => x - corner ℓ (c ())) ⁻¹' cube ℓ)
  rw [← h2]
  congr 2
  ext x
  simp

lemma fderiv_shift (ψ : Pos 3 → ℝ) (s x : Pos 3) : slopeSq (fun y => ψ (y + s)) x = slopeSq ψ (x + s) := by
  simp only [slopeSq, fderiv_comp_add_right]

/-- **A wave in a cube from its means over the cells.** -/
lemma integral_sq_cells_le {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) {ψ : Pos 3 → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in cube (M * ℓ), ψ x ^ 2 ≤ (∑ q : Fin 3 → Fin M, (ℓ ^ 3)⁻¹ * (∫ y in cube ℓ, ψ (y + corner ℓ q)) ^ 2) +
      ℓ ^ 2 / 2 * ∫ x in cube (M * ℓ), slopeSq ψ x := by
  rw [integral_cube_cells hℓ M (g := fun x => ψ x ^ 2) (hψ.continuous.pow 2), integral_cube_cells hℓ M (continuous_slopeSq hψ), mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  have h := integral_sq_cell_le hℓ (ψ := fun y => ψ (y + corner ℓ q)) (hψ.comp (contDiff_id.add contDiff_const))
  simpa only [fderiv_shift] using h

/-! ## C. Two waves with nearly the same means -/

lemma slopeSq_sub_le {ψ χ : Pos 3 → ℝ} (hψ : Differentiable ℝ ψ) (hχ : Differentiable ℝ χ) (x : Pos 3) :
    slopeSq (fun x => ψ x - χ x) x ≤ 2 * slopeSq ψ x + 2 * slopeSq χ x := by
  rw [slopeSq, slopeSq, slopeSq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [fderiv_fun_sub (hψ x) (hχ x), _root_.sub_apply]
  nlinarith [sq_nonneg (fderiv ℝ ψ x (Pi.single a 1) + fderiv ℝ χ x (Pi.single a 1))]

lemma integrable_mul_sq {f v : Pos 3 → ℝ} (hf : Continuous f) (hv : Continuous v) (hc : HasCompactSupport f) :
    Integrable fun x => v x * f x ^ 2 := by
  have h : Continuous fun x => v x * f x ^ 2 := hv.mul (hf.pow 2)
  refine h.integrable_of_hasCompactSupport (hc.mono fun x hx => ?_)
  rw [mem_support] at hx ⊢
  exact fun h => hx (by rw [h, zero_pow two_ne_zero, mul_zero])

lemma integral_le_of_two {f a b : Pos 3 → ℝ} {B : ℝ} (hf : Integrable f) (ha : Integrable a) (hb : Integrable b)
    (h : ∀ x, f x ≤ 2 * a x + 2 * b x) (hA : ∫ x, a x ≤ B) (hB : ∫ x, b x ≤ B) : ∫ x, f x ≤ 4 * B := by
  have h1 := integral_mono hf ((ha.const_mul 2).add (hb.const_mul 2)) h
  simp only [Pi.add_apply] at h1
  rw [integral_add (ha.const_mul 2) (hb.const_mul 2), integral_const_mul, integral_const_mul] at h1
  linarith

/-- The energies of the difference of two waves. -/
lemma energy_sub_le {w : Pos 3 → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x) {B : ℝ} {ψ χ : Pos 3 → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (k1 : ∫ x, slopeSq ψ x ≤ B) (k2 : ∫ x, slopeSq χ x ≤ B) (p1 : ∫ x, w x * ψ x ^ 2 ≤ B)
    (p2 : ∫ x, w x * χ x ^ 2 ≤ B) :
    ∫ x, w x * (ψ x - χ x) ^ 2 ≤ 4 * B ∧ ∫ x, slopeSq (fun x => ψ x - χ x) x ≤ 4 * B := by
  have hd1 : ContDiff ℝ 1 fun x => ψ x - χ x := hψ.sub hχ
  have hdc : HasCompactSupport fun x => ψ x - χ x := hψc.sub hχc
  have i2 := integrable_mul_sq hd1.continuous hw hdc
  have i3 := integrable_mul_sq hψ.continuous hw hψc
  have i4 := integrable_mul_sq hχ.continuous hw hχc
  have j1 := integrable_slopeSq hψ hψc
  have j2 := integrable_slopeSq hχ hχc
  refine ⟨integral_le_of_two i2 i3 i4 (fun x => ?_) p1 p2, integral_le_of_two (integrable_slopeSq hd1 hdc) j1 j2
    (fun x => slopeSq_sub_le (hψ.differentiable one_ne_zero) (hχ.differentiable one_ne_zero) x) k1 k2⟩
  have := mul_nonneg (h0 x) (sq_nonneg (ψ x + χ x))
  nlinarith

lemma setIntegral_shift (s : Pos 3) (P : Set (Pos 3)) (g : Pos 3 → ℝ) :
    ∫ x in P, g (x - s) = ∫ x in (fun x => x + s) ⁻¹' P, g x := by
  have h2 := (measurePreserving_add_right (volume : Measure (Pos 3)) s).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) (fun x => g (x - s)) P
  simpa using h2.symm

/-- The three small parts of a wave: outside the cube, the slope in the cells, and the means over the cells. -/
lemma integral_sq_parts_le {w : Pos 3 → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x) {D : ℝ} {d : Pos 3 → ℝ}
    (hd1 : ContDiff ℝ 1 d) (hdc : HasCompactSupport d) (e1 : ∫ x, w x * d x ^ 2 ≤ D) (e2 : ∫ x, slopeSq d x ≤ D)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) (s : Pos 3) {b δ : ℝ} (hb : 0 < b)
    (hout : ∀ x, x + s ∉ cube (M * ℓ) → b ≤ w x)
    (hmean : ∀ q : Fin 3 → Fin M, |∫ y in cube ℓ, d (y + corner ℓ q - s)| ≤ δ) :
    ∫ x, d x ^ 2 ≤ (M : ℝ) ^ 3 * ((ℓ ^ 3)⁻¹ * δ ^ 2) + ℓ ^ 2 / 2 * D + b⁻¹ * D := by
  have i1 : Integrable fun x => d x ^ 2 := by
    simpa using integrable_mul_sq hd1.continuous (v := fun _ => 1) continuous_const hdc
  have i2 := integrable_mul_sq hd1.continuous hw hdc
  have j3 := integrable_slopeSq hd1 hdc
  -- inside and outside the cube
  set S : Set (Pos 3) := (fun x => x + s) ⁻¹' cube (M * ℓ) with hS
  have hSm : MeasurableSet S := (measurable_add_const s) measurableSet_cube
  have e3 : ∫ x, d x ^ 2 ≤ (∫ x in S, d x ^ 2) + b⁻¹ * ∫ x, w x * d x ^ 2 := by
    rw [← integral_indicator hSm, ← integral_const_mul, ← integral_add (i1.indicator hSm) (i2.const_mul _)]
    refine integral_mono i1 ((i1.indicator hSm).add (i2.const_mul _)) fun x => ?_
    have h1 : 0 ≤ b⁻¹ * (w x * d x ^ 2) := mul_nonneg (inv_nonneg.2 hb.le) (mul_nonneg (h0 x) (sq_nonneg _))
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      linarith
    · simp only [Set.indicator_of_notMem hx, zero_add]
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      rw [← inv_mul_cancel₀ hb.ne']
      exact mul_le_mul_of_nonneg_left (hout x hx) (inv_nonneg.2 hb.le)
  have e4 := integral_sq_cells_le hℓ M (ψ := fun x => d (x - s)) (hd1.comp (contDiff_id.sub contDiff_const))
  rw [setIntegral_shift s _ (fun x => d x ^ 2), ← hS] at e4
  have e5 : ∫ x in cube (M * ℓ), slopeSq (fun x => d (x - s)) x ≤ D := by
    simp only [sub_eq_add_neg, fderiv_shift]
    simp only [← sub_eq_add_neg]
    rw [setIntegral_shift s _ (slopeSq d)]
    exact (setIntegral_le_integral j3 (ae_of_all _ (slopeSq_nonneg d))).trans e2
  have e6 : ∀ q : Fin 3 → Fin M, (ℓ ^ 3)⁻¹ * (∫ y in cube ℓ, d (y + corner ℓ q - s)) ^ 2 ≤ (ℓ ^ 3)⁻¹ * δ ^ 2 :=
    fun q => by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmean q) 2
  have e7 := sum_le_sum fun q (_ : q ∈ (univ : Finset (Fin 3 → Fin M))) => e6 q
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at e7
  push_cast at e7
  have e8 := mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ ℓ ^ 2 / 2)
  have e9 := mul_le_mul_of_nonneg_left e1 (inv_nonneg.2 hb.le)
  linarith

/-! ## D. The limit -/

/-- Outside a large cube, the trap is high. -/
lemma exists_cube {w : Pos 3 → ℝ} (hinf : Tendsto w (cocompact (Pos 3)) atTop) (b : ℝ) :
    ∃ L > 0, ∃ s : Pos 3, ∀ x, x + s ∉ cube L → b ≤ w x := by
  obtain ⟨K, hK, hKw⟩ := mem_cocompact.1 (hinf (Ici_mem_atTop b))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨2 * (|R| + 1), by positivity, fun _ => |R| + 1, fun x hx => hKw fun hxK => hx ?_⟩
  have h1 : ‖x‖ ≤ |R| + 1 := (mem_closedBall_zero_iff.1 (hR hxK)).trans (by linarith [le_abs_self R])
  simp only [cube, Set.mem_pi, Set.mem_univ, true_implies, Pi.add_apply, Set.mem_Icc]
  intro a
  have h2 := abs_le.1 ((norm_le_pi_norm x a).trans h1)
  constructor <;> linarith [h2.1, h2.2]

/-- Finitely many labels fix the waves of bounded energy up to `ε`. -/
lemma exists_labels {w : Pos 3 → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x)
    (hinf : Tendsto w (cocompact (Pos 3)) atTop) {B : ℝ} {ψ : ℕ → Pos 3 → ℝ} (hψ : ∀ n, ContDiff ℝ 1 (ψ n))
    (hc : ∀ n, HasCompactSupport (ψ n)) (hk : ∀ n, ∫ x, slopeSq (ψ n) x ≤ B)
    (hp : ∀ n, ∫ x, w x * ψ n x ^ 2 ≤ B) (hN : ∀ n, ∫ x, ψ n x ^ 2 ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (β : Type) (_ : Fintype β) (F : ℕ → β), ∀ m n, F m = F n → ∫ x, (ψ m x - ψ n x) ^ 2 < ε := by
  have hB : 0 ≤ B := (integral_nonneg (slopeSq_nonneg (ψ 0))).trans (hk 0)
  set b := 16 * B / ε + 1 with hb
  have hb0 : 0 < b := by positivity
  have t1 : b⁻¹ * (4 * B) ≤ ε / 4 := by
    rw [inv_mul_le_iff₀ hb0, hb]
    have : (16 * B / ε + 1) * (ε / 4) = 4 * B + ε / 4 := by field_simp; ring
    linarith
  obtain ⟨L, hL, s, hs⟩ := exists_cube hinf b
  -- the size of the cells
  have t2 : Tendsto (fun M : ℕ => (L / (M + 1 : ℕ)) ^ 2 / 2 * (4 * B)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => L / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat L).comp (tendsto_add_atTop_nat 1)
    have h2 := ((h1.pow 2).div_const 2).mul_const (4 * B)
    rwa [zero_pow two_ne_zero, zero_div, zero_mul] at h2
  obtain ⟨M, hM⟩ := (t2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  set ℓ := L / (M + 1 : ℕ) with hℓ
  have hM0 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hℓ0 : 0 < ℓ := div_pos hL hM0
  have hML : ((M + 1 : ℕ) : ℝ) * ℓ = L := mul_div_cancel₀ L hM0.ne'
  -- the accuracy of the means
  set P := ((M + 1 : ℕ) : ℝ) ^ 3 * (ℓ ^ 3)⁻¹ with hP
  have hP0 : 0 < P := by positivity
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, P * δ ^ 2 ≤ ε / 4 :=
    ⟨√(ε / 4 / P), Real.sqrt_pos.2 (by positivity), by
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hP0.ne']⟩
  set A : ℕ → (Fin 3 → Fin (M + 1)) → ℝ := fun n q => ∫ y in cube ℓ, ψ n (y + corner ℓ q - s) with hA
  have hAb : ∀ n, A n ∈ Metric.closedBall (0 : (Fin 3 → Fin (M + 1)) → ℝ) (ℓ ^ 3 + 1) := fun n => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro q
    have c1 : Continuous fun y : Pos 3 => ψ n (y + corner ℓ q - s) := (hψ n).continuous.comp (by fun_prop)
    have c2 := sq_integral_cell_le hℓ0 c1
    have i1 : Integrable fun x => ψ n x ^ 2 := by
      simpa using integrable_mul_sq (hψ n).continuous (v := fun _ => 1) continuous_const (hc n)
    have c3 : ∫ y in cube ℓ, ψ n (y + corner ℓ q - s) ^ 2 ≤ 1 := by
      have i2 : Integrable fun y => ψ n (y + (corner ℓ q - s)) ^ 2 := i1.comp_add_right _
      simp only [add_sub_assoc]
      refine (setIntegral_le_integral i2 (ae_of_all _ fun x => sq_nonneg _)).trans ?_
      rw [integral_add_right_eq_self (fun y => ψ n y ^ 2)]
      exact hN n
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have c4 : 0 < ℓ ^ 3 := by positivity
    have c5 := mul_le_mul_of_nonneg_left c3 c4.le
    simp only [hA]
    nlinarith
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : (Fin 3 → Fin (M + 1)) → ℝ) (ℓ ^ 3 + 1)).totallyBounded (δ / 2) (by positivity)
  have hch : ∀ n, ∃ y : t, dist (A n) y < δ / 2 := fun n => by
    obtain ⟨y, hy, hy2⟩ := Set.mem_iUnion₂.1 (hcov (hAb n))
    exact ⟨⟨y, hy⟩, hy2⟩
  choose F hF using hch
  refine ⟨t, ht.fintype, F, fun m n hmn => ?_⟩
  have h1 : dist (A m) (A n) ≤ δ := by
    have h2 := hF m
    rw [hmn] at h2
    linarith [dist_triangle_right (A m) (A n) (F n), hF n]
  obtain ⟨e1, e2⟩ := energy_sub_le hw h0 (hψ m) (hc m) (hψ n) (hc n) (hk m) (hk n) (hp m) (hp n)
  have h3 := integral_sq_parts_le hw h0 ((hψ m).sub (hψ n)) ((hc m).sub (hc n)) e1 e2 hℓ0 (M + 1) s hb0
    (δ := δ) (by rw [hML]; exact hs) fun q => by
      have c0 : Continuous fun y : Pos 3 => y + corner ℓ q - s := by fun_prop
      have c1 : IntegrableOn (fun y => ψ m (y + corner ℓ q - s)) (cube ℓ) :=
        ((hψ m).continuous.comp c0).continuousOn.integrableOn_compact isCompact_cube
      have c2 : IntegrableOn (fun y => ψ n (y + corner ℓ q - s)) (cube ℓ) :=
        ((hψ n).continuous.comp c0).continuousOn.integrableOn_compact isCompact_cube
      rw [integral_sub c1 c2]
      exact (dist_le_pi_dist (A m) (A n) q).trans h1
  have h4 : ((M + 1 : ℕ) : ℝ) ^ 3 * ((ℓ ^ 3)⁻¹ * δ ^ 2) = P * δ ^ 2 := by rw [hP]; ring
  rw [h4] at h3
  linarith

lemma sq_norm_toLp {u : Pos 3 → ℝ} (hu : MemLp u 2 volume) : ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

/-- The inequality of Cauchy and Schwarz. -/
lemma abs_integral_mul_le {u v : Pos 3 → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    |∫ x, u x * v x| ≤ √(∫ x, u x ^ 2) * √(∫ x, v x ^ 2) := by
  have h := abs_real_inner_le_norm (hv.toLp v) (hu.toLp u)
  rw [L2.inner_def] at h
  have e : ∫ x, inner ℝ (hv.toLp v x) (hu.toLp u x) = ∫ x, u x * v x := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hx'
    rw [hx, hx']
    simp
  rw [e] at h
  rw [← sq_norm_toLp hu, ← sq_norm_toLp hv, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]
  exact h

/-- **Waves of bounded energy in a trap that grows at infinity have a limit**: a subsequence converges in the
mean square and at almost every point. -/
theorem exists_limit_wave {w : Pos 3 → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x)
    (hinf : Tendsto w (cocompact (Pos 3)) atTop) {B : ℝ} {ψ : ℕ → Pos 3 → ℝ} (hψ : ∀ n, ContDiff ℝ 1 (ψ n))
    (hc : ∀ n, HasCompactSupport (ψ n)) (hk : ∀ n, ∫ x, slopeSq (ψ n) x ≤ B)
    (hp : ∀ n, ∫ x, w x * ψ n x ^ 2 ≤ B) (hN : ∀ n, ∫ x, ψ n x ^ 2 ≤ 1) :
    ∃ φ : Pos 3 → ℝ, MemLp φ 2 ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => ∫ x, (ψ (k n) x - φ x) ^ 2) atTop (𝓝 0) ∧
      ∀ᵐ x, Tendsto (fun n => ψ (k n) x) atTop (𝓝 (φ x)) := by
  have hL : ∀ n, MemLp (ψ n) 2 volume := fun n => (hψ n).continuous.memLp_of_hasCompactSupport (hc n)
  set f : ℕ → Lp ℝ 2 (volume : Measure (Pos 3)) := fun n => (hL n).toLp (ψ n) with hf
  have hdist : ∀ m n, dist (f m) (f n) ^ 2 = ∫ x, (ψ m x - ψ n x) ^ 2 := fun m n => by
    rw [dist_eq_norm, hf]
    simp only
    rw [← MemLp.toLp_sub, sq_norm_toLp]
    rfl
  have htb : TotallyBounded (Set.range f) := by
    refine Metric.totallyBounded_of_finite_discretization fun ε hε => ?_
    obtain ⟨β, hβ, F, hF⟩ := exists_labels hw h0 hinf hψ hc hk hp hN (by positivity : 0 < ε ^ 2)
    refine ⟨β, hβ, fun x => F x.2.choose, fun x y hxy => ?_⟩
    have h1 := hF _ _ hxy
    rw [← hdist, x.2.choose_spec, y.2.choose_spec] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
  obtain ⟨Φ, -, k, hk1, hk2⟩ := (htb.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    (x := f) fun n => subset_closure ⟨n, rfl⟩
  set φ : Pos 3 → ℝ := ⇑Φ with hφ
  have hφL : MemLp φ 2 volume := Lp.memLp Φ
  have h1 : Tendsto (fun n => eLpNorm (ψ (k n) - φ) 2 volume) atTop (𝓝 0) := by
    have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => f (k n)) Φ).1 hk2
    refine h2.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(hL (k n)).coeFn_toLp] with x hx
    simp only [Pi.sub_apply, hf, hx, hφ]
  have h3 : Tendsto (fun n => ∫ x, (ψ (k n) x - φ x) ^ 2) atTop (𝓝 0) := by
    have h4 := (tendsto_iff_dist_tendsto_zero.1 hk2).pow 2
    rw [zero_pow two_ne_zero] at h4
    refine h4.congr fun n => ?_
    rw [Function.comp_apply, dist_eq_norm, ← Lp.toLp_coeFn Φ hφL, hf]
    simp only
    rw [← MemLp.toLp_sub, sq_norm_toLp]
    rfl
  obtain ⟨j, hj1, hj2⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1).exists_seq_tendsto_ae
  exact ⟨φ, hφL, k ∘ j, hk1.comp hj1, h3.comp hj1.tendsto_atTop, hj2⟩

end PhyslibColdAtoms.DiluteGas
