/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import PhyslibQuantumMechanics.OneDimension.OscillatorPackets

/-!
# Products of oscillator levels are complete in `d` dimensions

## Overview

`d` oscillators, one along each axis, not necessarily equal. A square-integrable wave on `ℝᵈ` that is
orthogonal to every product `∏ᵢ ψ_{nᵢ}(xᵢ)` of their levels is zero.

## Key results

* `ae_zero_of_orthogonal` : one dimension, for any square-integrable wave. The starting point is
  Physlib's computation that the Fourier transform of `f e^{-x²/2ξ²}` vanishes; Fourier inversion is
  only used for smooth test functions, so Plancherel's theorem is not needed.
* `norm_integral_mul_sq_le` : `|∫ g f|² ≤ ∫ |g|² ∫ |f|²`.
* `memLp_prod` : a product of square-integrable functions of the separate coordinates is
  square integrable.
* `ae_zero_of_orthogonal_prod` : completeness of the products, by induction on the dimension.
-/

namespace PhyslibColdAtoms

open MeasureTheory Filter Topology Finset
open QuantumMechanics.OneDimension (HarmonicOscillator)
open scoped FourierTransform ContDiff

/-! ## A. One dimension -/

/-- **Completeness in one dimension.** A square-integrable wave orthogonal to every level of the
oscillator is zero almost everywhere. -/
theorem ae_zero_of_orthogonal (Q : HarmonicOscillator) {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (ho : ∀ n, ∫ x, Q.eigenfunction n x * f x = 0) : f =ᵐ[volume] 0 := by
  have hf' : QuantumMechanics.OneDimension.HilbertSpace.MemHS f := hf
  have ho' : ∀ n : ℕ, inner ℂ
      (QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n))
      (QuantumMechanics.OneDimension.HilbertSpace.mk hf') = 0 := fun n => by
    rw [QuantumMechanics.OneDimension.HilbertSpace.inner_mk_mk]
    simpa only [HarmonicOscillator.eigenfunction_conj] using ho n
  have h1 := Q.fourierIntegral_zero_of_mem_orthogonal f hf' ho'
  set g : ℝ → ℂ := fun x => f x * (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℝ) with hg
  have hξ := Q.ξ_pos
  have ig : Integrable g := by
    have h2 := QuantumMechanics.OneDimension.HilbertSpace.mul_gaussian_mem_Lp_one f hf'
      (1 / (2 * Q.ξ ^ 2)) 0 (by positivity)
    have h3 : (fun x => f x * (Real.exp (-(1 / (2 * Q.ξ ^ 2)) * (x - 0) ^ 2) : ℝ)) = g := by
      funext x; simp only [hg]; congr 3; ring
    rw [h3] at h2
    exact memLp_one_iff_integrable.mp h2
  have h4 : 𝓕 g = 0 := h1
  have h5 : ∀ᵐ x, g x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ig.locallyIntegrable fun u hu hc => ?_
    have hc' : HasCompactSupport fun x => (u x : ℂ) := hc.comp_left Complex.ofReal_zero
    have hu' : ContDiff ℝ ∞ fun x => (u x : ℂ) := Complex.ofRealCLM.contDiff.comp hu
    let U : SchwartzMap ℝ ℂ := hc'.toSchwartzMap hu'
    have h6 : ∫ ξ, 𝓕 g ξ • (𝓕⁻ U : SchwartzMap ℝ ℂ) ξ =
        ∫ x, g x • 𝓕 (𝓕⁻ U : SchwartzMap ℝ ℂ) x := by
      have h7 := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner ig
        ((𝓕⁻ U : SchwartzMap ℝ ℂ).integrable (μ := volume))
      rw [flip_innerₗ] at h7
      exact h7
    rw [h4, FourierTransform.fourier_fourierInv_eq] at h6
    simp only [Pi.zero_apply, zero_smul, integral_zero] at h6
    rw [h6]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change u x • g x = g x • (u x : ℂ)
    rw [Complex.real_smul, smul_eq_mul, mul_comm]
  filter_upwards [h5] with x hx
  simp only [hg, mul_eq_zero, Complex.ofReal_eq_zero, (Real.exp_pos _).ne', or_false] at hx
  exact hx

/-! ## B. Square-integrable functions -/

/-- **Cauchy-Schwarz**: `|∫ g f|² ≤ ∫ |g|² ∫ |f|²`. -/
theorem norm_integral_mul_sq_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {g f : X → ℂ}
    (hg : MemLp g 2 ν) (hf : MemLp f 2 ν) :
    ‖∫ x, g x * f x ∂ν‖ ^ 2 ≤ (∫ x, ‖g x‖ ^ 2 ∂ν) * ∫ x, ‖f x‖ ^ 2 ∂ν := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := ν) (f := g) (g := f)
    Real.HolderConjugate.two_two (by rwa [h2]) (by rwa [h2])
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have h0 : ‖∫ x, g x * f x ∂ν‖ ≤ ∫ x, ‖g x‖ * ‖f x‖ ∂ν := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul]
  have h3 := h0.trans h
  calc _ ≤ (√(∫ x, ‖g x‖ ^ 2 ∂ν) * √(∫ x, ‖f x‖ ^ 2 ∂ν)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = _ := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => by positivity),
          Real.sq_sqrt (integral_nonneg fun _ => by positivity)]

/-- A product of square-integrable functions of the separate coordinates is square integrable. -/
theorem memLp_prod {d : ℕ} {f : Fin d → ℝ → ℂ} (hf : ∀ i, MemLp (f i) 2 volume) :
    MemLp (fun x : Fin d → ℝ => ∏ i, f i (x i)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : Fin d → ℝ => ∏ i, f i (x i)) volume :=
    Finset.aestronglyMeasurable_fun_prod univ fun i _ =>
      (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval _ i)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h : Integrable (fun x : Fin d → ℝ => ∏ i, ‖f i (x i)‖ ^ 2) volume :=
    Integrable.fintype_prod (f := fun i y => ‖f i y‖ ^ 2) fun i =>
      (memLp_two_iff_integrable_sq_norm (hf i).aestronglyMeasurable).1 (hf i)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [norm_prod, prod_pow]

/-! ## C. Any dimension -/

/-- One step of the induction, on `ℝ × ℝᵈ` with any complete family in the second factor. -/
private theorem ae_zero_step {d : ℕ} (Q : HarmonicOscillator) {w : (Fin d → ℕ) → (Fin d → ℝ) → ℂ}
    (hw : ∀ n, MemLp (w n) 2 (volume : Measure (Fin d → ℝ)))
    (hY : ∀ h : (Fin d → ℝ) → ℂ, MemLp h 2 volume → (∀ n, ∫ y, w n y * h y = 0) → h =ᵐ[volume] 0)
    {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : MemLp F 2 ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))))
    (hi : ∀ a n, Integrable (fun p : ℝ × (Fin d → ℝ) => Q.eigenfunction a p.1 * (w n p.2 * F p))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))))
    (ho : ∀ a n, ∫ p, Q.eigenfunction a p.1 * (w n p.2 * F p)
      ∂((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) = 0) :
    F =ᵐ[(volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))] 0 := by
  have hF2 : Integrable (fun p => ‖F p‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hslice : ∀ᵐ t : ℝ, MemLp (fun y => F (t, y)) 2 volume := by
    filter_upwards [hF.aestronglyMeasurable.prodMk_left, hF2.prod_right_ae] with t h1 h2
    exact (memLp_two_iff_integrable_sq_norm h1).2 h2
  -- the amplitude of `w n` in each slice, as a function of the first coordinate
  have hH : ∀ n, (fun t : ℝ => ∫ y, w n y * F (t, y)) =ᵐ[volume] 0 := by
    intro n
    have hm : AEStronglyMeasurable (fun t : ℝ => ∫ y, w n y * F (t, y)) volume := by
      have h : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) => w n p.2 * F p)
          ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
        (hw n).aestronglyMeasurable.comp_snd.mul hF.aestronglyMeasurable
      exact h.integral_prod_right'
    refine ae_zero_of_orthogonal Q ((memLp_two_iff_integrable_sq_norm hm).2 ?_) fun a => ?_
    · refine (hF2.integral_prod_left.const_mul (∫ y, ‖w n y‖ ^ 2)).mono' (hm.norm.pow 2) ?_
      filter_upwards [hslice] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact norm_integral_mul_sq_le (hw n) ht
    · rw [← ho a n, integral_prod _ (hi a n)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      exact (integral_const_mul _ _).symm
  have h1 : ∀ᵐ t : ℝ, (fun y => F (t, y)) =ᵐ[volume] 0 := by
    filter_upwards [hslice, ae_all_iff.2 hH] with t ht h2
    exact hY _ ht h2
  have h2 : ∫ p, ‖F p‖ ^ 2 ∂((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) = 0 := by
    rw [integral_prod _ hF2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1] with t ht
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ht] with y hy
    simp only [Pi.zero_apply] at hy ⊢
    rw [hy]; simp
  have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hF2).1 h2
  filter_upwards [h3] with p hp
  simpa using hp

/-- **Completeness in `d` dimensions.** A square-integrable wave on `ℝᵈ` orthogonal to every product
of one-dimensional levels is zero almost everywhere. -/
theorem ae_zero_of_orthogonal_prod {d : ℕ} (Q : Fin d → HarmonicOscillator)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 volume)
    (ho : ∀ n : Fin d → ℕ, ∫ x, (∏ i, (Q i).eigenfunction (n i) (x i)) * f x = 0) :
    f =ᵐ[volume] 0 := by
  induction d with
  | zero =>
    have h := ho 0
    simp only [univ_eq_empty, prod_empty, one_mul] at h
    rw [integral_unique, volume_pi, measureReal_def, Measure.pi_empty_univ,
      ENNReal.toReal_one, one_smul] at h
    refine Eventually.of_forall fun x => ?_
    exact (congrArg f (Subsingleton.elim x _)).trans h
  | succ d ih =>
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hes0 : ∀ p : ℝ × (Fin d → ℝ), e.symm p 0 = p.1 := fun p =>
      Fin.insertNth_apply_same (α := fun _ => ℝ) 0 p.1 p.2
    have hesS : ∀ (p : ℝ × (Fin d → ℝ)) (i : Fin d), e.symm p i.succ = p.2 i := fun p i =>
      Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 p.1 p.2 i
    have hwave : ∀ n : Fin (d + 1) → ℕ,
        MemLp (fun x : Fin (d + 1) → ℝ => ∏ i, (Q i).eigenfunction (n i) (x i)) 2 volume :=
      fun n => memLp_prod fun i => (Q i).eigenfunction_memHS (n i)
    have hcons : ∀ (a : ℕ) (n : Fin d → ℕ) (p : ℝ × (Fin d → ℝ)),
        (Q 0).eigenfunction a p.1 * ((∏ i, (Q i.succ).eigenfunction (n i) (p.2 i)) *
          f (e.symm p)) = (∏ i, (Q i).eigenfunction ((Fin.cons a n : Fin (d + 1) → ℕ) i)
            (e.symm p i)) * f (e.symm p) := fun a n p => by
      rw [Fin.prod_univ_succ]
      simp only [hes0, hesS, Fin.cons_zero, Fin.cons_succ, mul_assoc]
    have hF : MemLp (fun p => f (e.symm p)) 2
        ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
      hf.comp_measurePreserving he.symm
    have hw : ∀ n : Fin d → ℕ, MemLp (fun y : Fin d → ℝ =>
        ∏ i, (Q i.succ).eigenfunction (n i) (y i)) 2 volume := fun n =>
      memLp_prod (f := fun i => (Q i.succ).eigenfunction (n i)) fun i =>
        (Q i.succ).eigenfunction_memHS (n i)
    have hi : ∀ (a : ℕ) (n : Fin d → ℕ), Integrable (fun p : ℝ × (Fin d → ℝ) =>
        (Q 0).eigenfunction a p.1 * ((∏ i, (Q i.succ).eigenfunction (n i) (p.2 i)) *
          f (e.symm p))) ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) := by
      intro a n
      have h1 : Integrable (fun x => (∏ i, (Q i).eigenfunction
          ((Fin.cons a n : Fin (d + 1) → ℕ) i) (x i)) * f x) volume :=
        (hwave (Fin.cons a n)).integrable_mul hf
      have h2 := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 h1
      exact h2.congr (Eventually.of_forall fun p => (hcons a n p).symm)
    have ho' : ∀ (a : ℕ) (n : Fin d → ℕ), ∫ p : ℝ × (Fin d → ℝ),
        (Q 0).eigenfunction a p.1 * ((∏ i, (Q i.succ).eigenfunction (n i) (p.2 i)) *
          f (e.symm p)) ∂((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) = 0 := by
      intro a n
      rw [integral_congr_ae (Eventually.of_forall (hcons a n))]
      have h2 := he.symm.integral_comp' (f := e.symm) (fun x => (∏ i, (Q i).eigenfunction
          ((Fin.cons a n : Fin (d + 1) → ℕ) i) (x i)) * f x)
      exact h2.trans (ho _)
    have hY : ∀ h : (Fin d → ℝ) → ℂ, MemLp h 2 volume → (∀ n : Fin d → ℕ,
        ∫ y, (∏ i, (Q i.succ).eigenfunction (n i) (y i)) * h y = 0) → h =ᵐ[volume] 0 :=
      fun h h1 h2 => ih (fun i => Q i.succ) h1 h2
    have h := ae_zero_step (Q 0) hw hY hF hi ho'
    have h2 := he.quasiMeasurePreserving.ae h
    filter_upwards [h2] with x hx
    simpa using hx

end PhyslibColdAtoms
