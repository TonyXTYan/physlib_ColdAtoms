/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import Physlib.QuantumMechanics.PlanckConstant

/-!
# The Gross-Pitaevskii energy, from many atoms in one state

## Overview

`N` identical bosons of mass `m` in a potential `V`, with a pair interaction `w(xᵢ - xⱼ)`, have the
energy

  `E[Ψ] = ∑ᵢ ∫ ((ħ²/2m)|∇ᵢΨ|² + V(xᵢ)|Ψ|²) + ½ ∑_{i≠j} ∫ w(xᵢ - xⱼ)|Ψ|²`.

If all atoms are in one state, `Ψ = ψ(x₁)⋯ψ(x_N)`, this file computes `E` without approximation, and
takes the range of `w` to zero.

## Key results

* `manyEnergy_product` : `E = N (∫ ((ħ²/2m)|∇ψ|² + V|ψ|²) + ((N-1)/2) ∬ w(x-y)|ψ(x)|²|ψ(y)|²)`.
  Each atom sees the `N - 1` others.
* `tendsto_pairEnergy` : shrinking the range at fixed `g = ∫ w` turns the double integral into
  `g ∫ |ψ|⁴`.
* `tendsto_manyEnergy` : so `E` tends to the Gross-Pitaevskii energy `∫ ((ħ²/2m)|∇φ|² + V|φ|² +
  ½g'|φ|⁴)` of `φ = √N ψ`, with `g' = g (N-1)/N`.
* `groundEnergy_le` : for `V, w ≥ 0`, the lowest energy of `N` atoms is at most that of the best
  product state.

## What is assumed

That all atoms share one state is an assumption about `Ψ` in this file. `groundEnergy_le` is the easy
half of its justification. The other half, that for many weakly interacting atoms no correlated state
does better to leading order, is stated here as `MeanFieldLimit` and proved in `MeanField` for bounded
interactions of a certain kind. Its counterpart for dilute gases in a trap with a short-range force is the
theorem of Lieb, Seiringer and Yngvason on the energy, which is proved in `DiluteGas.TrapLimit` for repulsive
forces of finite range, with the coupling `4πħ²a/m`.

The coupling found here is `g = ∫ w`. This is the Born value, not `4πħ²a/m` with the scattering
length `a`: a product state ignores that two atoms avoid each other at short distance, and for a
strong short-range force the two differ.

Integrals that diverge count as zero, as everywhere in Mathlib. `IsState` and `IsOneState` list the
finiteness conditions under which the energies mean what they say.
-/

namespace PhyslibColdAtoms.ManyAtoms

open MeasureTheory Filter Topology Finset Constants
open scoped NNReal ENNReal

/-- A point in space, with `d` coordinates. -/
abbrev Pos (d : ℕ) := Fin d → ℝ

variable {d N : ℕ}

/-! ## A. Energies -/

/-- The derivative along axis `a`. -/
noncomputable def partialD (a : Fin d) (f : Pos d → ℂ) (x : Pos d) : ℂ :=
  fderiv ℝ f x (Pi.single a 1)

/-- `|∇ψ|²`. -/
noncomputable def gradSq (ψ : Pos d → ℂ) (x : Pos d) : ℝ := ∑ a, ‖partialD a ψ x‖ ^ 2

/-- `|∇ᵢΨ|²`, the gradient with respect to the position of atom `i`. -/
noncomputable def gradSqAt (i : Fin N) (Ψ : (Fin N → Pos d) → ℂ) (X : Fin N → Pos d) : ℝ :=
  gradSq (fun y => Ψ (Function.update X i y)) (X i)

/-- Energy of the `N`-atom wave function `Ψ`. -/
noncomputable def manyEnergy (m : ℝ) (V w : Pos d → ℝ) (Ψ : (Fin N → Pos d) → ℂ) : ℝ :=
  ∑ i, (ℏ ^ 2 / (2 * m) * ∫ X, gradSqAt i Ψ X) + ∑ i, (∫ X, V (X i) * ‖Ψ X‖ ^ 2) +
    1 / 2 * ∑ i, ∑ j ∈ univ.erase i, ∫ X, w (X i - X j) * ‖Ψ X‖ ^ 2

/-- Kinetic and potential energy of one atom in the state `ψ`. -/
noncomputable def oneBody (m : ℝ) (V : Pos d → ℝ) (ψ : Pos d → ℂ) : ℝ :=
  ℏ ^ 2 / (2 * m) * (∫ x, gradSq ψ x) + ∫ x, V x * ‖ψ x‖ ^ 2

/-- Interaction energy `∬ w(x - y)|ψ(x)|²|ψ(y)|²` of two atoms in the state `ψ`. -/
noncomputable def pairEnergy (w : Pos d → ℝ) (ψ : Pos d → ℂ) : ℝ :=
  ∫ z : Pos d × Pos d, w (z.1 - z.2) * (‖ψ z.1‖ ^ 2 * ‖ψ z.2‖ ^ 2)

/-- The Gross-Pitaevskii energy `∫ ((ħ²/2m)|∇φ|² + V|φ|² + ½g|φ|⁴)`. -/
noncomputable def gpEnergy (m g : ℝ) (V : Pos d → ℝ) (φ : Pos d → ℂ) : ℝ :=
  oneBody m V φ + g / 2 * ∫ x, ‖φ x‖ ^ 4

/-- `N` atoms in the same state. -/
noncomputable def product (N : ℕ) (ψ : Pos d → ℂ) (X : Fin N → Pos d) : ℂ := ∏ i, ψ (X i)

/-- Exchanging atoms changes nothing: the product state is bosonic. -/
theorem product_perm (ψ : Pos d → ℂ) (σ : Equiv.Perm (Fin N)) (X : Fin N → Pos d) :
    product N ψ (X ∘ σ) = product N ψ X :=
  Equiv.prod_comp σ fun i => ψ (X i)

/-! ## B. Integrals over all atoms -/

section Integrals

variable {E ι : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ] [Fintype ι]

/-- Independent atoms, each with density `r`, have the product density. -/
theorem pi_withDensity {r : E → ℝ≥0} (hi : Integrable (fun x => (r x : ℝ)) μ) :
    Measure.pi (fun _ : ι => μ.withDensity fun x => (r x : ℝ≥0∞)) =
      (Measure.pi fun _ : ι => μ).withDensity fun X => ((∏ i, r (X i) : ℝ≥0) : ℝ≥0∞) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_coe_eq_integral]
  · simp only [NNReal.coe_prod]
    rw [integral_fintype_prod_eq_prod (fun _ x => (r x : ℝ)),
      ENNReal.ofReal_prod_of_nonneg (s := univ) (f := fun i => ∫ x in s i, (r x : ℝ) ∂μ)
        fun i _ => integral_nonneg fun x => (r x).2]
    refine prod_congr rfl fun i _ => ?_
    rw [withDensity_apply _ (hs i), lintegral_coe_eq_integral _ hi.restrict]
  · simp only [NNReal.coe_prod]
    exact Integrable.fintype_prod (f := fun _ x => (r x : ℝ)) fun i => hi.restrict

variable {r : E → ℝ≥0} (hr : Measurable r) (hi : Integrable (fun x => (r x : ℝ)) μ)
  (h1 : ∫ x, (r x : ℝ) ∂μ = 1)

omit [SigmaFinite μ] in
include hi h1 in
theorem isProbabilityMeasure_withDensity :
    IsProbabilityMeasure (μ.withDensity fun x => (r x : ℝ≥0∞)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_coe_eq_integral _ hi,
    h1, ENNReal.ofReal_one]⟩

include hr hi h1 in
/-- Two different atoms are distributed as `r ⊗ r`. -/
theorem map_pair [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    ((Measure.pi fun _ : ι => μ).withDensity fun X => ((∏ i, r (X i) : ℝ≥0) : ℝ≥0∞)).map
        (fun X => (X i, X j)) =
      (μ.prod μ).withDensity fun z => ((r z.1 * r z.2 : ℝ≥0) : ℝ≥0∞) := by
  have := isProbabilityMeasure_withDensity hi h1
  have h2 : Measurable fun x => (r x : ℝ≥0∞) := hr.coe_nnreal_ennreal
  rw [← pi_withDensity hi]
  have h3 := (ProbabilityTheory.iIndepFun_pi (ι := ι) (X := fun _ => id)
    (μ := fun _ : ι => μ.withDensity fun x => (r x : ℝ≥0∞)) fun _ => aemeasurable_id).indepFun hij
  have h4 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 h3
  have h5 := (measurePreserving_eval (fun _ : ι => μ.withDensity fun x => (r x : ℝ≥0∞)) i).map_eq
  have h6 := (measurePreserving_eval (fun _ : ι => μ.withDensity fun x => (r x : ℝ≥0∞)) j).map_eq
  refine h4.trans ?_
  rw [show (fun X : ι → E => X i) = Function.eval i from rfl,
    show (fun X : ι → E => X j) = Function.eval j from rfl, h5, h6, prod_withDensity h2 h2]
  simp only [ENNReal.coe_mul]

include hr hi h1 in
/-- A function of two atoms, averaged over all of them. -/
theorem integral_pair [DecidableEq ι] {i j : ι} (hij : i ≠ j) {F : E × E → ℝ} (hF : Measurable F) :
    ∫ X, F (X i, X j) * ∏ k, (r (X k) : ℝ) ∂(Measure.pi fun _ : ι => μ) =
      ∫ z, F z * (r z.1 * r z.2) ∂(μ.prod μ) := by
  have hm : Measurable fun X : ι → E => ∏ i, r (X i) :=
    Finset.measurable_prod _ fun i _ => hr.comp (measurable_pi_apply i)
  have hm2 : Measurable fun z : E × E => r z.1 * r z.2 :=
    (hr.comp measurable_fst).mul (hr.comp measurable_snd)
  have h2 := integral_map (μ := (Measure.pi fun _ : ι => μ).withDensity
      fun X => ((∏ i, r (X i) : ℝ≥0) : ℝ≥0∞))
    (φ := fun X => (X i, X j)) (by fun_prop) hF.aestronglyMeasurable
  rw [map_pair hr hi h1 hij, integral_withDensity_eq_integral_smul hm2,
    integral_withDensity_eq_integral_smul hm] at h2
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, NNReal.coe_prod] at h2
  simp only [mul_comm (F _)]
  exact h2.symm

include hr hi h1 in
theorem integrable_pair [DecidableEq ι] {i j : ι} (hij : i ≠ j) {F : E × E → ℝ} (hF : Measurable F)
    (hFi : Integrable (fun z => F z * (r z.1 * r z.2)) (μ.prod μ)) :
    Integrable (fun X => F (X i, X j) * ∏ k, (r (X k) : ℝ)) (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable fun X : ι → E => ∏ i, r (X i) :=
    Finset.measurable_prod _ fun i _ => hr.comp (measurable_pi_apply i)
  have hm2 : Measurable fun z : E × E => r z.1 * r z.2 :=
    (hr.comp measurable_fst).mul (hr.comp measurable_snd)
  have h2 : Integrable F ((μ.prod μ).withDensity fun z => ((r z.1 * r z.2 : ℝ≥0) : ℝ≥0∞)) := by
    rw [integrable_withDensity_iff_integrable_smul hm2]
    simpa only [NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_comm] using hFi
  rw [← map_pair hr hi h1 hij, integrable_map_measure hF.aestronglyMeasurable (by fun_prop),
    integrable_withDensity_iff_integrable_smul hm] at h2
  simpa only [NNReal.smul_def, smul_eq_mul, NNReal.coe_prod, Function.comp, mul_comm] using h2

omit [MeasurableSpace E] in
theorem mul_prod_erase' [DecidableEq ι] (h ρ : E → ℝ) (i : ι) (X : ι → E) :
    h (X i) * ∏ j ∈ univ.erase i, ρ (X j) = ∏ j, (if j = i then h else ρ) (X j) := by
  rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl]
  exact congrArg _ (prod_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)])

/-- A function of one atom, averaged over all of them. -/
theorem integral_one [DecidableEq ι] {ρ : E → ℝ} (h1 : ∫ x, ρ x ∂μ = 1) (h : E → ℝ) (i : ι) :
    ∫ X, h (X i) * ∏ j ∈ univ.erase i, ρ (X j) ∂(Measure.pi fun _ : ι => μ) = ∫ x, h x ∂μ := by
  simp only [mul_prod_erase' h ρ i]
  rw [integral_fintype_prod_eq_prod (fun j => if j = i then h else ρ), ← mul_prod_erase _ _ (mem_univ i),
    ite_eq_left rfl, prod_eq_one fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj), h1], mul_one]

theorem integrable_one [DecidableEq ι] {ρ h : E → ℝ} (hρ : Integrable ρ μ) (hh : Integrable h μ)
    (i : ι) :
    Integrable (fun X => h (X i) * ∏ j ∈ univ.erase i, ρ (X j)) (Measure.pi fun _ : ι => μ) := by
  simp only [mul_prod_erase' h ρ i]
  exact Integrable.fintype_prod (f := fun j => if j = i then h else ρ) fun j => by
    split_ifs <;> assumption

end Integrals

/-! ## C. The energy of a product state -/

theorem norm_product_sq (ψ : Pos d → ℂ) (X : Fin N → Pos d) :
    ‖product N ψ X‖ ^ 2 = ∏ i, ‖ψ (X i)‖ ^ 2 := by
  rw [product, norm_prod, prod_pow]

theorem gradSqAt_product {ψ : Pos d → ℂ} (hψ : Differentiable ℝ ψ) (i : Fin N) (X : Fin N → Pos d) :
    gradSqAt i (product N ψ) X = gradSq ψ (X i) * ∏ j ∈ univ.erase i, ‖ψ (X j)‖ ^ 2 := by
  have h : (fun y => product N ψ (Function.update X i y)) =
      fun y => (∏ j ∈ univ.erase i, ψ (X j)) * ψ y := by
    ext y
    rw [product, ← mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_comm]
    exact congrArg (· * _) (prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_erase hj)])
  simp only [gradSqAt, gradSq, partialD, h, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [((hψ (X i)).hasFDerivAt.const_mul _).fderiv, _root_.smul_apply, smul_eq_mul, norm_mul,
    mul_pow, norm_prod, prod_pow, mul_comm]

theorem measurable_nnnorm_sq {ψ : Pos d → ℂ} (hψ : Differentiable ℝ ψ) :
    Measurable fun x => ‖ψ x‖₊ ^ 2 :=
  (hψ.continuous.nnNorm.pow 2).measurable

/-- **Energy of `N` atoms in one state**, exactly: `N` times the energy of one atom, which sees the
`N - 1` others. -/
theorem manyEnergy_product {ψ : Pos d → ℂ} (hψ : Differentiable ℝ ψ) (h1 : ∫ x, ‖ψ x‖ ^ 2 = 1)
    (m : ℝ) (V : Pos d → ℝ) {w : Pos d → ℝ} (hw : Measurable w) :
    manyEnergy m V w (product N ψ) = N * (oneBody m V ψ + (N - 1) / 2 * pairEnergy w ψ) := by
  have hi : Integrable fun x => ((‖ψ x‖₊ ^ 2 : ℝ≥0) : ℝ) := by
    by_contra h
    simp only [NNReal.coe_pow, coe_nnNorm] at h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  have hk : ∀ i : Fin N, ∫ X, gradSqAt i (product N ψ) X = ∫ x, gradSq ψ x := fun i => by
    simp only [gradSqAt_product hψ]
    exact integral_one h1 (gradSq ψ) i
  have hV : ∀ i : Fin N, ∫ X, V (X i) * ‖product N ψ X‖ ^ 2 = ∫ x, V x * ‖ψ x‖ ^ 2 := fun i => by
    rw [← integral_one (ι := Fin N) h1 (fun x => V x * ‖ψ x‖ ^ 2) i]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [norm_product_sq]
    rw [mul_assoc, mul_prod_erase _ (fun j => ‖ψ (X j)‖ ^ 2) (mem_univ i)]
  have hp : ∀ i : Fin N, ∀ j ∈ univ.erase i, ∫ X, w (X i - X j) * ‖product N ψ X‖ ^ 2 =
      pairEnergy w ψ := fun i j hj => by
    have h := integral_pair (measurable_nnnorm_sq hψ) hi (by simpa using h1) (ne_of_mem_erase hj).symm
      (F := fun z => w (z.1 - z.2)) (hw.comp measurable_sub)
    simp only [NNReal.coe_pow, coe_nnNorm] at h
    simp only [norm_product_sq]
    exact h
  simp only [manyEnergy, hk, hV, sum_congr rfl (hp _), sum_const, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, nsmul_eq_mul, oneBody]
  rcases N with _ | N
  · simp
  · push_cast [Nat.add_sub_cancel]
    ring

/-! ## D. Short range -/

/-- The interaction `w` with its range shrunk by `ε` and `∫ w` kept: `ε⁻ᵈ w(x/ε)`. -/
noncomputable def shortRange (w : Pos d → ℝ) (ε : ℝ) (x : Pos d) : ℝ := (ε ^ d)⁻¹ * w (ε⁻¹ • x)

theorem integrable_shortRange {w : Pos d → ℝ} (hw : Integrable w) {ε : ℝ} (hε : 0 < ε) :
    Integrable (shortRange w ε) :=
  (hw.comp_smul (inv_ne_zero hε.ne')).const_mul _

/-- Averaging a density with the shrunk interaction samples it at distances `εu`. -/
theorem integral_shortRange (w ρ : Pos d → ℝ) {ε : ℝ} (hε : 0 < ε) (x : Pos d) :
    ∫ y, shortRange w ε (x - y) * ρ y = ∫ u, w u * ρ (x - ε • u) := by
  have h1 := integral_sub_left_eq_self (fun y => shortRange w ε y * ρ (x - y)) volume x
  simp only [sub_sub_cancel] at h1
  rw [h1]
  have h2 := Measure.integral_comp_smul (volume : Measure (Pos d))
    (fun y => shortRange w ε y * ρ (x - y)) ε
  have hd : Module.finrank ℝ (Pos d) = d := by simp
  rw [hd, abs_of_pos (inv_pos.2 (pow_pos hε d)), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (pow_pos hε d).ne',
    ← integral_const_mul] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have := (pow_pos hε d).ne'
  simp only [shortRange, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  field_simp

/-- The pair energy is finite for an integrable interaction and a bounded density. -/
theorem integrable_pairDensity {w ρ : Pos d → ℝ} (hw : Integrable w) (hc : Continuous ρ)
    (hρ : Integrable ρ) {M : ℝ} (hM : ∀ x, |ρ x| ≤ M) :
    Integrable fun z : Pos d × Pos d => w (z.1 - z.2) * (ρ z.1 * ρ z.2) := by
  have h := hρ.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hw (μ := volume) (ν := volume)
  have h2 := h.bdd_mul (c := M) (f := fun z : Pos d × Pos d => ρ z.1)
    (hc.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa using hM z.1)
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  ring

/-- **Short-range limit.** With `g = ∫ w` fixed and the range going to zero, the double integral over
the density becomes `g ∫ ρ²`. -/
theorem tendsto_shortRange {w ρ : Pos d → ℝ} (hw : Integrable w) (hc : Continuous ρ)
    (hρ : Integrable ρ) {M : ℝ} (hM : ∀ x, |ρ x| ≤ M) :
    Tendsto (fun ε => ∫ z : Pos d × Pos d, shortRange w ε (z.1 - z.2) * (ρ z.1 * ρ z.2)) (𝓝[>] 0)
      (𝓝 ((∫ x, w x) * ∫ x, ρ x ^ 2)) := by
  have h1 : ∀ ε, 0 < ε → ∫ z : Pos d × Pos d, shortRange w ε (z.1 - z.2) * (ρ z.1 * ρ z.2) =
      ∫ x, ρ x * ∫ u, w u * ρ (x - ε • u) := fun ε hε => by
    rw [Measure.volume_eq_prod,
      integral_prod _ (integrable_pairDensity (integrable_shortRange hw hε) hc hρ hM)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_shortRange w ρ hε x, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  -- at each point
  have h2 : ∀ x, Tendsto (fun ε : ℝ => ∫ u, w u * ρ (x - ε • u)) (𝓝[>] 0) (𝓝 (∫ u, w u * ρ x)) :=
    fun x => by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖w u‖ * M) ?_ ?_
      (hw.norm.mul_const M) ?_
    · exact Eventually.of_forall fun ε => hw.aestronglyMeasurable.mul
        (hc.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun u => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · refine Eventually.of_forall fun u => Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun ε : ℝ => w u * ρ (x - ε • u) := by fun_prop
      simpa using this.tendsto 0
  have h3 : Tendsto (fun ε : ℝ => ∫ x, ρ x * ∫ u, w u * ρ (x - ε • u)) (𝓝[>] 0)
      (𝓝 (∫ x, ρ x * ∫ u, w u * ρ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ρ x‖ * ∫ u, ‖w u‖ * M) ?_ ?_
      (hρ.norm.mul_const _) (Eventually.of_forall fun x => (h2 x).const_mul _)
    · refine Eventually.of_forall fun ε => hc.aestronglyMeasurable.mul ?_
      have h4 : AEStronglyMeasurable (fun z : Pos d × Pos d => w z.2 * ρ (z.1 - ε • z.2))
          ((volume : Measure (Pos d)).prod volume) :=
        hw.aestronglyMeasurable.comp_snd.mul
          (hc.comp (by fun_prop : Continuous fun z : Pos d × Pos d => z.1 - ε • z.2)).aestronglyMeasurable
      exact h4.integral_prod_right'
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hw.norm.mul_const M)
        (Eventually.of_forall fun u => ?_)) (norm_nonneg _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have h5 : ∫ x, ρ x * ∫ u, w u * ρ x = (∫ x, w x) * ∫ x, ρ x ^ 2 := by
    simp only [integral_mul_const]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [h5] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (h1 ε hε).symm

theorem tendsto_pairEnergy {w : Pos d → ℝ} (hw : Integrable w) {ψ : Pos d → ℂ} (hc : Continuous ψ)
    (hi : Integrable fun x => ‖ψ x‖ ^ 2) {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) :
    Tendsto (fun ε => pairEnergy (shortRange w ε) ψ) (𝓝[>] 0)
      (𝓝 ((∫ x, w x) * ∫ x, ‖ψ x‖ ^ 4)) := by
  have h := tendsto_shortRange hw (ρ := fun x => ‖ψ x‖ ^ 2) (by fun_prop) hi (M := M ^ 2) fun x => by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
  simp only [← pow_mul, Nat.reduceMul] at h
  exact h

/-- `√N ψ` is normalised to the number of atoms. -/
theorem gpEnergy_sqrt_mul {ψ : Pos d → ℂ} (hψ : Differentiable ℝ ψ) (m g : ℝ) (V : Pos d → ℝ)
    (n : ℕ) :
    gpEnergy m g V (fun x => (√n : ℂ) * ψ x) =
      n * (oneBody m V ψ + n * g / 2 * ∫ x, ‖ψ x‖ ^ 4) := by
  have hn : ‖((√n : ℝ) : ℂ)‖ ^ 2 = n := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt n.cast_nonneg]
  have h1 : ∀ x, gradSq (fun x => (√n : ℂ) * ψ x) x = n * gradSq ψ x := fun x => by
    simp only [gradSq, partialD, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [((hψ x).hasFDerivAt.const_mul _).fderiv, _root_.smul_apply, smul_eq_mul, norm_mul,
      mul_pow, hn]
  have h2 : ∀ x, ‖(√n : ℂ) * ψ x‖ ^ 2 = n * ‖ψ x‖ ^ 2 := fun x => by rw [norm_mul, mul_pow, hn]
  have h4 : ∀ x, ‖(√n : ℂ) * ψ x‖ ^ 4 = n ^ 2 * ‖ψ x‖ ^ 4 := fun x => by
    rw [show 4 = 2 * 2 from rfl, pow_mul, h2, mul_pow, ← pow_mul]
  simp only [gpEnergy, oneBody, h1, h2, h4, mul_left_comm (V _), integral_const_mul]
  ring

/-- **The Gross-Pitaevskii energy from many atoms.** `N` atoms in one state `ψ`, with an interaction
whose range goes to zero at fixed `g = ∫ w`: the energy tends to the Gross-Pitaevskii energy of
`√N ψ`, with coupling `g (N-1)/N` because no atom interacts with itself. -/
theorem tendsto_manyEnergy {w : Pos d → ℝ} (hwm : Measurable w) (hw : Integrable w) {ψ : Pos d → ℂ}
    (hψ : Differentiable ℝ ψ) (h1 : ∫ x, ‖ψ x‖ ^ 2 = 1) {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (hN : N ≠ 0)
    (m : ℝ) (V : Pos d → ℝ) :
    Tendsto (fun ε => manyEnergy m V (shortRange w ε) (product N ψ)) (𝓝[>] 0)
      (𝓝 (gpEnergy m ((∫ x, w x) * ((N - 1) / N)) V fun x => (√N : ℂ) * ψ x)) := by
  have hi : Integrable fun x => ‖ψ x‖ ^ 2 := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  have h2 := (((tendsto_pairEnergy hw hψ.continuous hi hM).const_mul (((N : ℝ) - 1) / 2)).const_add
    (oneBody m V ψ)).const_mul (N : ℝ)
  have h3 : ∀ ε, manyEnergy m V (shortRange w ε) (product N ψ) =
      N * (oneBody m V ψ + (N - 1) / 2 * pairEnergy (shortRange w ε) ψ) := fun ε =>
    manyEnergy_product hψ h1 m V ((hwm.comp (measurable_const_smul _)).const_mul _)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [gpEnergy_sqrt_mul hψ]
  simp only [h3]
  convert h2 using 2
  field_simp

/-! ## E. The lowest energy -/

/-- Wave functions of `N` bosons with a well-defined energy: symmetric, normalised, differentiable in
each atom, with finite kinetic, potential and interaction energy. -/
structure IsState (V w : Pos d → ℝ) (Ψ : (Fin N → Pos d) → ℂ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X
  norm : ∫ X, ‖Ψ X‖ ^ 2 = 1
  diff : ∀ i X, Differentiable ℝ fun y => Ψ (Function.update X i y)
  kinetic : ∀ i, Integrable (gradSqAt i Ψ)
  potential : ∀ i, Integrable fun X => V (X i) * ‖Ψ X‖ ^ 2
  interaction : ∀ i j, i ≠ j → Integrable fun X => w (X i - X j) * ‖Ψ X‖ ^ 2

/-- The energies that `N` atoms can have. -/
def energies (N : ℕ) (m : ℝ) (V w : Pos d → ℝ) : Set ℝ :=
  {E | ∃ Ψ : (Fin N → Pos d) → ℂ, IsState V w Ψ ∧ manyEnergy m V w Ψ = E}

/-- The lowest energy of `N` atoms, as an infimum. -/
noncomputable def groundEnergy (N : ℕ) (m : ℝ) (V w : Pos d → ℝ) : ℝ := sInf (energies N m V w)

/-- One-atom states with a well-defined energy. -/
structure IsOneState (V w : Pos d → ℝ) (ψ : Pos d → ℂ) : Prop where
  norm : ∫ x, ‖ψ x‖ ^ 2 = 1
  diff : Differentiable ℝ ψ
  kinetic : Integrable (gradSq ψ)
  potential : Integrable fun x => V x * ‖ψ x‖ ^ 2
  interaction : Integrable fun z : Pos d × Pos d => w (z.1 - z.2) * (‖ψ z.1‖ ^ 2 * ‖ψ z.2‖ ^ 2)

theorem IsOneState.integrable {V w : Pos d → ℝ} {ψ : Pos d → ℂ} (h : IsOneState V w ψ) :
    Integrable fun x => ‖ψ x‖ ^ 2 := by
  by_contra h2
  have h1 := h.norm
  rw [integral_undef h2] at h1
  exact zero_ne_one h1

/-- `N` atoms in one such state form a state of `N` bosons. -/
theorem isState_product {V w : Pos d → ℝ} (hw : Measurable w) {ψ : Pos d → ℂ}
    (h : IsOneState V w ψ) : IsState V w (product N ψ) where
  symm σ X := product_perm ψ σ X
  norm := by
    simp only [norm_product_sq]
    rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin N => fun x => ‖ψ x‖ ^ 2)]
    simp [h.norm]
  diff i X := by
    have h1 : (fun y => product N ψ (Function.update X i y)) =
        fun y => ψ y * ∏ j ∈ univ.erase i, ψ (X j) := by
      ext y
      rw [product, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
      exact congrArg _ (prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj)])
    rw [h1]
    exact h.diff.mul_const _
  kinetic i := by
    have h1 := integrable_one (ι := Fin N) h.integrable h.kinetic i
    exact h1.congr (Eventually.of_forall fun X => (gradSqAt_product h.diff i X).symm)
  potential i := by
    refine (integrable_one (ι := Fin N) h.integrable h.potential i).congr
      (Eventually.of_forall fun X => ?_)
    simp only [norm_product_sq]
    rw [mul_assoc, mul_prod_erase _ (fun j => ‖ψ (X j)‖ ^ 2) (mem_univ i)]
  interaction i j hij := by
    have h2 : Integrable (fun z : Pos d × Pos d => w (z.1 - z.2) * (‖ψ z.1‖ ^ 2 * ‖ψ z.2‖ ^ 2))
        ((volume : Measure (Pos d)).prod volume) := h.interaction
    have h1 := integrable_pair (measurable_nnnorm_sq h.diff) (by simpa using h.integrable)
      (by simpa using h.norm) hij (F := fun z => w (z.1 - z.2)) (hw.comp measurable_sub)
      (by simpa only [NNReal.coe_pow, coe_nnNorm] using h2)
    simp only [NNReal.coe_pow, coe_nnNorm] at h1
    simp only [norm_product_sq]
    exact h1

theorem gradSq_nonneg (ψ : Pos d → ℂ) (x : Pos d) : 0 ≤ gradSq ψ x := sum_nonneg fun _ _ => sq_nonneg _

theorem manyEnergy_nonneg {m : ℝ} (hm : 0 < m) {V w : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hw : ∀ x, 0 ≤ w x) (Ψ : (Fin N → Pos d) → ℂ) : 0 ≤ manyEnergy m V w Ψ := by
  refine add_nonneg (add_nonneg (sum_nonneg fun i _ => ?_) (sum_nonneg fun i _ => ?_))
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_))
  · exact mul_nonneg (by positivity) (integral_nonneg fun X => gradSq_nonneg _ _)
  · exact integral_nonneg fun X => mul_nonneg (hV _) (sq_nonneg _)
  · exact integral_nonneg fun X => mul_nonneg (hw _) (sq_nonneg _)

/-- **The lowest energy is at most that of a condensate**: for every one-atom state `ψ`. -/
theorem groundEnergy_le {m : ℝ} (hm : 0 < m) {V w : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hw : ∀ x, 0 ≤ w x) (hwm : Measurable w) {ψ : Pos d → ℂ} (h : IsOneState V w ψ) :
    groundEnergy N m V w ≤ N * (oneBody m V ψ + (N - 1) / 2 * pairEnergy w ψ) := by
  rw [← manyEnergy_product h.diff h.norm m V hwm]
  refine csInf_le ⟨0, ?_⟩ ⟨_, isState_product hwm h, rfl⟩
  rintro _ ⟨Ψ, _, rfl⟩
  exact manyEnergy_nonneg hm hV hw Ψ

/-- Mean-field limit: with an interaction `w/(N-1)`, weak enough that each atom feels a potential of
fixed size, the lowest energy per atom tends to the lowest energy of a condensate. `groundEnergy_le`
shows that it cannot end up higher. `ManyAtoms.meanFieldLimit` in `MeanField` proves the limit for `V ≥ 0`
and every `w` that is a difference of two interactions of positive type. -/
def MeanFieldLimit (m : ℝ) (V w : Pos d → ℝ) : Prop :=
  Tendsto (fun N : ℕ => groundEnergy N m V (fun x => w x / (N - 1)) / N) atTop
    (𝓝 (sInf {E | ∃ ψ, IsOneState V w ψ ∧ oneBody m V ψ + 1 / 2 * pairEnergy w ψ = E}))

/-- The proved half of `MeanFieldLimit`, for each number `N ≥ 2` of atoms. -/
theorem groundEnergy_div_le {m : ℝ} (hm : 0 < m) {V w : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hw : ∀ x, 0 ≤ w x) (hwm : Measurable w) (hN : 2 ≤ N) {ψ : Pos d → ℂ} (h : IsOneState V w ψ) :
    groundEnergy N m V (fun x => w x / (N - 1)) / N ≤ oneBody m V ψ + 1 / 2 * pairEnergy w ψ := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N - 1 := by linarith
  have h2 : IsOneState V (fun x => w x / (N - 1)) ψ :=
    ⟨h.norm, h.diff, h.kinetic, h.potential, by
      refine (h.interaction.div_const ((N : ℝ) - 1)).congr (Eventually.of_forall fun z => ?_)
      simp only
      ring⟩
  have h3 := groundEnergy_le (N := N) hm hV (fun x => div_nonneg (hw x) h0.le) (hwm.div_const _) h2
  have h4 : pairEnergy (fun x => w x / (N - 1)) ψ = pairEnergy w ψ / (N - 1) := by
    rw [pairEnergy, pairEnergy, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  rw [div_le_iff₀ (by linarith)]
  refine h3.trans_eq ?_
  rw [h4]
  field_simp

end PhyslibColdAtoms.ManyAtoms
