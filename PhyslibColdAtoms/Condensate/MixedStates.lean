/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import PhyslibColdAtoms.Condensate.PositiveType

/-!
# One state does at least as well as a mixture

## Overview

The energy per atom of a condensate in the state `ψ`, with the interaction `w` shared among all atoms,
is the Hartree energy `∫ ((ħ²/2m)|∇ψ|² + V|ψ|²) + ½ ∬ w |ψ|²|ψ|²`.

Take atoms spread over several states `f₁, …, f_K`, with the density `ρ = ∑ₖ |fₖ|²`. The single state
`√ρ` has the same density, so the same potential and interaction energy, and it does not have more
kinetic energy: `|∇√ρ|² ≤ ∑ₖ |∇fₖ|²`. So a mixture is never below the best single state.

`√ρ` need not be differentiable where `ρ = 0`. The proof uses `√(ρ + δ²) - δ`, which is, and lets
`δ → 0`.

## Key results

* `gradSq_smoothRoot_le` : the kinetic energy of `√(∑ₖ |fₖ|² + δ²) - δ` is at most that of the `fₖ`.
* `mixture_ge` : if `e` is a lower bound for the Hartree energy of every state, it is one for every
  finite mixture.
* `mixture_ge_integral` : the same for a mixture over any probability space, by drawing `K → ∞`
  states from it.
-/

namespace PhyslibColdAtoms.ManyAtoms

open MeasureTheory Filter Topology Finset Constants

variable {d K : ℕ}

/-! ## A. Waves of one atom, not normalised -/

/-- Waves with a finite number of atoms, kinetic energy and potential energy. -/
structure IsWave (V : Pos d → ℝ) (f : Pos d → ℂ) : Prop where
  diff : Differentiable ℝ f
  density : Integrable fun x => ‖f x‖ ^ 2
  kinetic : Integrable (gradSq f)
  potential : Integrable fun x => V x * ‖f x‖ ^ 2

/-- Interaction energy `∬ w(x - y)|f(x)|²|g(y)|²` between two clouds. -/
noncomputable def pairing (w : Pos d → ℝ) (f g : Pos d → ℂ) : ℝ :=
  ∫ z : Pos d × Pos d, w (z.1 - z.2) * (‖f z.1‖ ^ 2 * ‖g z.2‖ ^ 2)

theorem pairing_self (w : Pos d → ℝ) (f : Pos d → ℂ) : pairing w f f = pairEnergy w f := rfl

theorem IsOneState.isWave {V w : Pos d → ℝ} {ψ : Pos d → ℂ} (h : IsOneState V w ψ) : IsWave V ψ :=
  ⟨h.diff, h.integrable, h.kinetic, h.potential⟩

section Scaling

variable {f : Pos d → ℂ}

theorem gradSq_const_mul (hf : Differentiable ℝ f) (c : ℂ) (x : Pos d) :
    gradSq (fun x => c * f x) x = ‖c‖ ^ 2 * gradSq f x := by
  simp only [gradSq, partialD, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [((hf x).hasFDerivAt.const_mul _).fderiv, _root_.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem norm_const_mul_sq (c : ℂ) (x : Pos d) : ‖c * f x‖ ^ 2 = ‖c‖ ^ 2 * ‖f x‖ ^ 2 := by
  rw [norm_mul, mul_pow]

theorem oneBody_const_mul (hf : Differentiable ℝ f) (m : ℝ) (V : Pos d → ℝ) (c : ℂ) :
    oneBody m V (fun x => c * f x) = ‖c‖ ^ 2 * oneBody m V f := by
  simp only [oneBody, gradSq_const_mul hf, norm_const_mul_sq, mul_left_comm (V _),
    integral_const_mul]
  ring

theorem pairing_const_mul (w : Pos d → ℝ) (f g : Pos d → ℂ) (a b : ℂ) :
    pairing w (fun x => a * f x) (fun x => b * g x) = ‖a‖ ^ 2 * ‖b‖ ^ 2 * pairing w f g := by
  simp only [pairing, norm_const_mul_sq, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)

theorem IsWave.const_mul {V : Pos d → ℝ} (h : IsWave V f) (c : ℂ) : IsWave V fun x => c * f x where
  diff := h.diff.const_mul c
  density := by
    simp only [norm_const_mul_sq]
    exact h.density.const_mul _
  kinetic := by
    have e : gradSq (fun x => c * f x) = fun x => ‖c‖ ^ 2 * gradSq f x :=
      funext (gradSq_const_mul h.diff c)
    rw [e]
    exact h.kinetic.const_mul _
  potential := by
    simp only [norm_const_mul_sq, mul_left_comm (V _)]
    exact h.potential.const_mul _

theorem oneBody_nonneg {m : ℝ} (hm : 0 < m) {V : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x) (f : Pos d → ℂ) :
    0 ≤ oneBody m V f :=
  add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun x => gradSq_nonneg f x))
    (integral_nonneg fun x => mul_nonneg (hV x) (sq_nonneg _))

end Scaling

section Pairing

variable {w : Pos d → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)

include hwm hC in
theorem integrable_pairing {r s : Pos d → ℝ} (hr : Integrable r) (hs : Integrable s) :
    Integrable fun z : Pos d × Pos d => w (z.1 - z.2) * (r z.1 * s z.2) :=
  (hr.mul_prod hs).bdd_mul (c := C) (hwm.comp measurable_sub).aestronglyMeasurable
    (Eventually.of_forall fun _ => hC _)

include hC in
theorem abs_pairing_le {f g : Pos d → ℂ} (hf : Integrable fun x => ‖f x‖ ^ 2)
    (hg : Integrable fun x => ‖g x‖ ^ 2) :
    |pairing w f g| ≤ C * ((∫ x, ‖f x‖ ^ 2) * ∫ x, ‖g x‖ ^ 2) := by
  rw [← integral_prod_mul (μ := volume) (ν := volume) (fun x => ‖f x‖ ^ 2) fun x => ‖g x‖ ^ 2,
    ← integral_const_mul, pairing, Measure.volume_eq_prod, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hf.mul_prod hg).const_mul C) (Eventually.of_forall fun z => ?_)
  have h0 : 0 ≤ ‖f z.1‖ ^ 2 * ‖g z.2‖ ^ 2 := by positivity
  rw [norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (hC _) h0

/-- `e` is a lower bound for the Hartree energy of every state of one atom. -/
def IsHartreeBound (m : ℝ) (V w : Pos d → ℝ) (e : ℝ) : Prop :=
  ∀ ψ, IsOneState V w ψ → e ≤ oneBody m V ψ + 1 / 2 * pairEnergy w ψ

include hwm hC in
/-- A wave with `∫|ψ|² = 1` is a state. -/
theorem IsWave.isOneState {V : Pos d → ℝ} {f : Pos d → ℂ} (h : IsWave V f) (h1 : ∫ x, ‖f x‖ ^ 2 = 1) :
    IsOneState V w f :=
  ⟨h1, h.diff, h.kinetic, h.potential, integrable_pairing hwm hC h.density h.density⟩

include hwm hC in
/-- The bound for a wave with any number of atoms. -/
theorem IsHartreeBound.wave {m : ℝ} {V : Pos d → ℝ} {e : ℝ} (he : IsHartreeBound m V w e)
    {f : Pos d → ℂ} (h : IsWave V f) :
    e * (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (∫ x, ‖f x‖ ^ 2) * oneBody m V f + 1 / 2 * pairEnergy w f := by
  set S := ∫ x, ‖f x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | h0
  · have h1 := abs_pairing_le hC h.density h.density
    rw [← hS, ← h0, mul_zero, mul_zero, pairing_self] at h1
    rw [← h0, abs_nonpos_iff.1 h1]
    simp
  · have hc : ‖(((√S)⁻¹ : ℝ) : ℂ)‖ ^ 2 = S⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hS0]
    have h2 := he _ ((h.const_mul (((√S)⁻¹ : ℝ) : ℂ)).isOneState hwm hC (by
      simp only [norm_const_mul_sq, integral_const_mul, hc]
      exact inv_mul_cancel₀ h0.ne'))
    rw [oneBody_const_mul h.diff, ← pairing_self, pairing_const_mul, hc, pairing_self] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg S)
    refine (le_of_eq (mul_comm _ _)).trans (h3.trans_eq ?_)
    field_simp

end Pairing

/-! ## B. The root of a density -/

/-- `√(∑ₖ |fₖ|² + δ²) - δ`: differentiable, and close to `√(∑ₖ |fₖ|²)` for small `δ`. -/
noncomputable def smoothRoot (f : Fin K → Pos d → ℂ) (δ : ℝ) (x : Pos d) : ℂ :=
  ((√(∑ k, ‖f k x‖ ^ 2 + δ ^ 2) - δ : ℝ) : ℂ)

section SmoothRoot

variable {f : Fin K → Pos d → ℂ} {δ : ℝ}

theorem norm_smoothRoot_sq (f : Fin K → Pos d → ℂ) (δ : ℝ) (x : Pos d) :
    ‖smoothRoot f δ x‖ ^ 2 = (√(∑ k, ‖f k x‖ ^ 2 + δ ^ 2) - δ) ^ 2 := by
  rw [smoothRoot, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem density_nonneg (f : Fin K → Pos d → ℂ) (x : Pos d) : 0 ≤ ∑ k, ‖f k x‖ ^ 2 :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem norm_smoothRoot_sq_le (hδ : 0 < δ) (x : Pos d) :
    ‖smoothRoot f δ x‖ ^ 2 ≤ ∑ k, ‖f k x‖ ^ 2 := by
  have h0 := density_nonneg f x
  rw [norm_smoothRoot_sq]
  have h1 := Real.sq_sqrt (by positivity : 0 ≤ ∑ k, ‖f k x‖ ^ 2 + δ ^ 2)
  have h2 : δ ≤ √(∑ k, ‖f k x‖ ^ 2 + δ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith

theorem hasFDerivAt_smoothRoot (hf : ∀ k, Differentiable ℝ (f k)) (hδ : 0 < δ) (x : Pos d) :
    HasFDerivAt (smoothRoot f δ) (Complex.ofRealCLM.comp
      ((1 / (2 * √(∑ k, ‖f k x‖ ^ 2 + δ ^ 2))) •
        ∑ k, 2 • (innerSL ℝ (f k x)).comp (fderiv ℝ (f k) x))) x := by
  have h0 := density_nonneg f x
  have h1 : HasFDerivAt (fun y => ∑ k, ‖f k y‖ ^ 2)
      (∑ k, 2 • (innerSL ℝ (f k x)).comp (fderiv ℝ (f k) x)) x :=
    HasFDerivAt.fun_sum fun k _ => (hf k x).hasFDerivAt.norm_sq
  have h2 := ((h1.add_const (δ ^ 2)).sqrt (by positivity)).sub_const δ
  exact Complex.ofRealCLM.hasFDerivAt.comp x h2

/-- **The root of a density has the least kinetic energy.** -/
theorem gradSq_smoothRoot_le (hf : ∀ k, Differentiable ℝ (f k)) (hδ : 0 < δ) (x : Pos d) :
    gradSq (smoothRoot f δ) x ≤ ∑ k, gradSq (f k) x := by
  have h0 := density_nonneg f x
  simp only [gradSq]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  have hpos : 0 < ∑ k, ‖f k x‖ ^ 2 + δ ^ 2 := by positivity
  have h1 : partialD a (smoothRoot f δ) x = (((√(∑ k, ‖f k x‖ ^ 2 + δ ^ 2))⁻¹ *
      ∑ k, inner ℝ (f k x) (partialD a (f k) x) : ℝ) : ℂ) := by
    rw [partialD, (hasFDerivAt_smoothRoot hf hδ x).fderiv]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.sum_apply,
      innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul, partialD, ← mul_sum]
    congr 1
    push_cast
    field_simp
  rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hpos.le,
    inv_mul_le_iff₀ hpos]
  have h2 : |∑ k, inner ℝ (f k x) (partialD a (f k) x)| ≤ ∑ k, ‖f k x‖ * ‖partialD a (f k) x‖ :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_real_inner_le_norm _ _)
  calc _ = |∑ k, inner ℝ (f k x) (partialD a (f k) x)| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ k, ‖f k x‖ * ‖partialD a (f k) x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ ≤ (∑ k, ‖f k x‖ ^ 2) * ∑ k, ‖partialD a (f k) x‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg δ])
        (sum_nonneg fun _ _ => sq_nonneg _)

theorem continuous_density (hf : ∀ k, Differentiable ℝ (f k)) :
    Continuous fun x => ∑ k, ‖f k x‖ ^ 2 :=
  continuous_finsetSum _ fun k _ => (hf k).continuous.norm.pow 2

theorem continuous_smoothRoot (hf : ∀ k, Differentiable ℝ (f k)) (δ : ℝ) :
    Continuous (smoothRoot f δ) := by
  have := continuous_density hf
  unfold smoothRoot
  fun_prop

variable {V : Pos d → ℝ}

/-- A potential energy density, sampled with the smoothed density. -/
theorem potential_smoothRoot (hδ : 0 < δ) (x : Pos d) : V x * ‖smoothRoot f δ x‖ ^ 2 =
    (V x * ∑ k, ‖f k x‖ ^ 2) * (‖smoothRoot f δ x‖ ^ 2 / ∑ k, ‖f k x‖ ^ 2) := by
  rcases (density_nonneg f x).eq_or_lt with h | h
  · have h1 := norm_smoothRoot_sq_le (f := f) hδ x
    rw [← h] at h1
    rw [le_antisymm h1 (sq_nonneg _)]
    simp
  · field_simp

theorem integrable_density (hf : ∀ k, IsWave V (f k)) : Integrable fun x => ∑ k, ‖f k x‖ ^ 2 :=
  integrable_finsetSum _ fun k _ => (hf k).density

theorem integrable_potential_density (hf : ∀ k, IsWave V (f k)) :
    Integrable fun x => V x * ∑ k, ‖f k x‖ ^ 2 := by
  simp only [mul_sum]
  exact integrable_finsetSum _ fun k _ => (hf k).potential

theorem isWave_smoothRoot (hf : ∀ k, IsWave V (f k)) (hδ : 0 < δ) : IsWave V (smoothRoot f δ) := by
  have hc := continuous_smoothRoot (fun k => (hf k).diff) δ
  have hc2 := continuous_density fun k => (hf k).diff
  refine ⟨fun x => (hasFDerivAt_smoothRoot (fun k => (hf k).diff) hδ x).differentiableAt, ?_, ?_, ?_⟩
  · refine (integrable_density hf).mono' (hc.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_smoothRoot_sq_le hδ x
  · refine (integrable_finsetSum univ fun k _ => (hf k).kinetic).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · refine Measurable.aestronglyMeasurable (Finset.measurable_sum _ fun a _ => ?_)
      exact (measurable_fderiv_apply_const ℝ _ _).norm.pow_const 2
    · rw [Real.norm_of_nonneg (gradSq_nonneg _ _)]
      exact gradSq_smoothRoot_le (fun k => (hf k).diff) hδ x
  · simp only [potential_smoothRoot hδ]
    refine (integrable_potential_density hf).mul_bdd (c := 1)
      ((hc.norm.pow 2).measurable.div hc2.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (density_nonneg f x))]
    exact div_le_one_of_le₀ (norm_smoothRoot_sq_le hδ x) (density_nonneg f x)

theorem tendsto_smoothRoot (f : Fin K → Pos d → ℂ) (x : Pos d) :
    Tendsto (fun n : ℕ => ‖smoothRoot f (1 / ((n : ℝ) + 1)) x‖ ^ 2) atTop (𝓝 (∑ k, ‖f k x‖ ^ 2)) := by
  simp only [norm_smoothRoot_sq]
  have h : Continuous fun δ : ℝ => (√(∑ k, ‖f k x‖ ^ 2 + δ ^ 2) - δ) ^ 2 := by fun_prop
  have h1 := (h.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 : (√(∑ k, ‖f k x‖ ^ 2 + 0 ^ 2) - 0) ^ 2 = ∑ k, ‖f k x‖ ^ 2 := by
    rw [sub_zero, Real.sq_sqrt (by have := density_nonneg f x; positivity)]; ring
  rw [h2] at h1
  exact h1

end SmoothRoot

/-! ## C. Mixtures -/

/-- A bound for the sum over any `K` samples is one for the average. -/
theorem le_average_of_samples {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {o : Ω → ℝ} (ho : Integrable o P) {F : Ω × Ω → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ z, |F z| ≤ C) {e : ℝ}
    (h : ∀ K : ℕ, 0 < K → ∀ᵐ Y ∂(Measure.pi fun _ : Fin K => P),
      e * (K : ℝ) ^ 2 ≤ K * ∑ k, o (Y k) + 1 / 2 * ∑ k, ∑ l, F (Y k, Y l)) :
    e ≤ ∫ Y, o Y ∂P + 1 / 2 * ∫ z, F z ∂(P.prod P) := by
  suffices h0 : 0 ≤ ∫ Y, o Y ∂P + 1 / 2 * ∫ z, F z ∂(P.prod P) - e by linarith
  refine nonneg_of_forall_sample
    (b := 1 / 2 * (∫ Y, F (Y, Y) ∂P - ∫ z, F z ∂(P.prod P))) fun K hK => ?_
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have i1 : ∀ k : Fin K, Integrable (fun Y : Fin K → Ω => o (Y k)) (Measure.pi fun _ : Fin K => P) :=
    fun k => integrable_comp_eval (μ := fun _ : Fin K => P) ho
  have i2 : Integrable (fun Y : Fin K → Ω => ∑ k, ∑ l, F (Y k, Y l))
      (Measure.pi fun _ : Fin K => P) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      integrable_of_bdd (hF.comp (by fun_prop)) fun Y => hC _
  have j1 : Integrable (fun Y : Fin K → Ω => (K : ℝ) * ∑ k, o (Y k))
      (Measure.pi fun _ : Fin K => P) := (integrable_finsetSum univ fun k _ => i1 k).const_mul _
  have j2 : Integrable (fun Y : Fin K → Ω => 1 / 2 * ∑ k, ∑ l, F (Y k, Y l))
      (Measure.pi fun _ : Fin K => P) := i2.const_mul _
  have h6 := integral_mono_ae (integrable_const _) (j1.add j2) (h K hK)
  simp only [Pi.add_apply] at h6
  have e1 : ∀ k : Fin K, ∫ Y, o (Y k) ∂(Measure.pi fun _ : Fin K => P) = ∫ Y, o Y ∂P :=
    fun k => integral_comp_eval (μ := fun _ : Fin K => P) (f := o) ho.aestronglyMeasurable
  rw [integral_const, probReal_univ, one_smul, integral_add j1 j2, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun k _ => i1 k, integral_sample_sum hF hC] at h6
  simp only [e1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
  generalize ∫ Y, o Y ∂P = A at h6 ⊢
  generalize ∫ z, F z ∂(P.prod P) = D at h6 ⊢
  generalize ∫ Y, F (Y, Y) ∂P = D' at h6 ⊢
  have h7 : 0 ≤ ((K : ℝ) * (K * A) + 1 / 2 * (K * (K - 1) * D + K * D') - e * K ^ 2) / K ^ 2 :=
    div_nonneg (by linarith) (by positivity)
  refine h7.trans_eq ?_
  field_simp
  ring

section Mixture

variable {w : Pos d → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
  {m : ℝ} (hm : 0 < m) {V : Pos d → ℝ} {e : ℝ} (he : IsHartreeBound m V w e)

include hwm hC hm he in
/-- **A finite mixture is not below the best state.** The `fₖ` need not be normalised: `∫|fₖ|²` is the
weight of the state. -/
theorem mixture_ge {f : Fin K → Pos d → ℂ} (hf : ∀ k, IsWave V (f k)) :
    e * (∑ k, ∫ x, ‖f k x‖ ^ 2) ^ 2 ≤ (∑ k, ∫ x, ‖f k x‖ ^ 2) * ∑ k, oneBody m V (f k) +
      1 / 2 * ∑ k, ∑ l, pairing w (f k) (f l) := by
  set ρ : Pos d → ℝ := fun x => ∑ k, ‖f k x‖ ^ 2 with hρ
  have hρ0 : ∀ x, 0 ≤ ρ x := density_nonneg f
  have hρi : Integrable ρ := integrable_density hf
  have hVi : Integrable fun x => V x * ρ x := integrable_potential_density hf
  set u : ℕ → Pos d → ℂ := fun n => smoothRoot f (1 / ((n : ℝ) + 1)) with hu
  have hδ : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hw1 : ∀ n, IsWave V (u n) := fun n => isWave_smoothRoot hf (hδ n)
  have hle : ∀ n x, ‖u n x‖ ^ 2 ≤ ρ x := fun n x => norm_smoothRoot_sq_le (hδ n) x
  have ht : ∀ x, Tendsto (fun n => ‖u n x‖ ^ 2) atTop (𝓝 (ρ x)) := tendsto_smoothRoot f
  -- the three limits
  have l1 : Tendsto (fun n => ∫ x, ‖u n x‖ ^ 2) atTop (𝓝 (∫ x, ρ x)) :=
    tendsto_integral_of_dominated_convergence ρ (fun n => (hw1 n).density.aestronglyMeasurable) hρi
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle n x) (Eventually.of_forall ht)
  have l2 : Tendsto (fun n => ∫ x, V x * ‖u n x‖ ^ 2) atTop (𝓝 (∫ x, V x * ρ x)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖V x * ρ x‖)
      (fun n => (hw1 n).potential.aestronglyMeasurable) hVi.norm
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hρ0 x)]
        exact mul_le_mul_of_nonneg_left (hle n x) (norm_nonneg _))
      (Eventually.of_forall fun x => (ht x).const_mul _)
  have l3 : Tendsto (fun n => pairEnergy w (u n)) atTop
      (𝓝 (∫ z : Pos d × Pos d, w (z.1 - z.2) * (ρ z.1 * ρ z.2))) :=
    tendsto_integral_of_dominated_convergence (fun z => C * (ρ z.1 * ρ z.2))
      (fun n => (integrable_pairing hwm hC (hw1 n).density (hw1 n).density).aestronglyMeasurable)
      ((hρi.mul_prod hρi).const_mul C)
      (fun n => Eventually.of_forall fun z => by
        have h1 : 0 ≤ ‖u n z.1‖ ^ 2 * ‖u n z.2‖ ^ 2 := by positivity
        rw [norm_mul, Real.norm_of_nonneg h1]
        exact mul_le_mul (hC _) (mul_le_mul (hle n _) (hle n _) (sq_nonneg _) (hρ0 _)) h1
          ((abs_nonneg _).trans (hC 0)))
      (Eventually.of_forall fun z => ((ht z.1).mul (ht z.2)).const_mul _)
  -- the kinetic energy
  have hk : ∀ n, ∫ x, gradSq (u n) x ≤ ∑ k, ∫ x, gradSq (f k) x := fun n => by
    rw [← integral_finsetSum _ fun k _ => (hf k).kinetic]
    exact integral_mono (hw1 n).kinetic (integrable_finsetSum _ fun k _ => (hf k).kinetic)
      (gradSq_smoothRoot_le (fun k => (hf k).diff) (hδ n))
  have h1 : ∀ n, e * (∫ x, ‖u n x‖ ^ 2) ^ 2 ≤ (∫ x, ‖u n x‖ ^ 2) *
      (ℏ ^ 2 / (2 * m) * (∑ k, ∫ x, gradSq (f k) x) + ∫ x, V x * ‖u n x‖ ^ 2) +
        1 / 2 * pairEnergy w (u n) := fun n => by
    refine (he.wave hwm hC (hw1 n)).trans ?_
    have h2 : 0 ≤ ∫ x, ‖u n x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h3 : 0 ≤ ℏ ^ 2 / (2 * m) := by positivity
    rw [oneBody]
    gcongr
    exact hk n
  have h2 := le_of_tendsto_of_tendsto' ((l1.pow 2).const_mul e)
    ((l1.mul (l2.const_add _)).add (l3.const_mul (1 / 2))) h1
  -- sums over the mixture
  have e1 : ∫ x, ρ x = ∑ k, ∫ x, ‖f k x‖ ^ 2 := integral_finsetSum _ fun k _ => (hf k).density
  have e2 : ∫ x, V x * ρ x = ∑ k, ∫ x, V x * ‖f k x‖ ^ 2 := by
    simp only [hρ, mul_sum]
    exact integral_finsetSum _ fun k _ => (hf k).potential
  have e3 : ∫ z : Pos d × Pos d, w (z.1 - z.2) * (ρ z.1 * ρ z.2) =
      ∑ k, ∑ l, pairing w (f k) (f l) := by
    have e4 : ∀ z : Pos d × Pos d, w (z.1 - z.2) * (ρ z.1 * ρ z.2) =
        ∑ k, ∑ l, w (z.1 - z.2) * (‖f k z.1‖ ^ 2 * ‖f l z.2‖ ^ 2) := fun z => by
      simp only [hρ]
      rw [sum_mul_sum, mul_sum]
      exact sum_congr rfl fun k _ => mul_sum _ _ _
    simp only [e4]
    have hi : ∀ k l, Integrable fun z : Pos d × Pos d =>
        w (z.1 - z.2) * (‖f k z.1‖ ^ 2 * ‖f l z.2‖ ^ 2) := fun k l =>
      integrable_pairing hwm hC (hf k).density (hf l).density
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
    exact sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hi k l
  rw [e1, e2, e3] at h2
  simpa only [oneBody, sum_add_distrib, ← mul_sum] using h2

include hwm hC hm he in
/-- **A mixture over any probability space is not below the best state.** -/
theorem mixture_ge_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : Ω → Pos d → ℂ} (h1 : ∀ᵐ Y ∂P, IsWave V (ψ Y) ∧ ∫ x, ‖ψ Y x‖ ^ 2 = 1)
    (h2 : ∀ Y, Integrable (fun x => ‖ψ Y x‖ ^ 2) ∧ ∫ x, ‖ψ Y x‖ ^ 2 ≤ 1)
    (ho : Integrable (fun Y => oneBody m V (ψ Y)) P)
    (hD : Measurable fun z : Ω × Ω => pairing w (ψ z.1) (ψ z.2)) :
    e ≤ ∫ Y, oneBody m V (ψ Y) ∂P + 1 / 2 * ∫ z, pairing w (ψ z.1) (ψ z.2) ∂(P.prod P) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hb : ∀ z : Ω × Ω, |pairing w (ψ z.1) (ψ z.2)| ≤ C := fun z => by
    refine (abs_pairing_le hC (h2 z.1).1 (h2 z.2).1).trans (mul_le_of_le_one_right hC0 ?_)
    exact (mul_le_mul (h2 z.1).2 (h2 z.2).2 (integral_nonneg fun x => sq_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  refine le_average_of_samples ho hD hb fun K _ => ?_
  have h4 : ∀ᵐ Y ∂(Measure.pi fun _ : Fin K => P), ∀ k,
      IsWave V (ψ (Y k)) ∧ ∫ x, ‖ψ (Y k) x‖ ^ 2 = 1 :=
    ae_all_iff.2 fun k =>
      (measurePreserving_eval (fun _ : Fin K => P) k).quasiMeasurePreserving.ae h1
  filter_upwards [h4] with Y hY
  have h5 := mixture_ge hwm hC hm he (f := fun k => ψ (Y k)) fun k => (hY k).1
  simpa only [(hY _).2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h5

end Mixture

end PhyslibColdAtoms.ManyAtoms
