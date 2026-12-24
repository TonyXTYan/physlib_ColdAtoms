/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Hermitian
import PhyslibColdAtoms.ClassicalField.Averages
import PhyslibColdAtoms.ClassicalField.Flow
import PhyslibColdAtoms.ClassicalField.ThermalField

/-!
# The thermal state under the projected equation, and noise that keeps the number of atoms

## Overview

First the projected Gross-Pitaevskii equation without damping and noise: it has exactly one solution
from every initial field, for all times, and this motion leaves the thermal state as it is.

Then energy damping, the second kind of noise in the stochastic projected equation. It turns the phases
of the field, `dc = i Aₖc ∘ dWₖ + …` with Hermitian matrices `Aₖ`, for example
`(Aₖ)ᵢⱼ = ∫ φᵢ* uₖ φⱼ` with real functions `uₖ`. It never changes the number of atoms.

## Key results

* `Modes.exists_projected_flow` : existence for all times, uniqueness, conservation of energy and number,
  and conservation of volume in the space of amplitudes.
* `Modes.gibbs`, `Modes.measurePreserving_gibbs` : the thermal state as a probability measure, and
  **the projected equation keeps it exactly**.
* `phaseKick`, `scattering_regular`, `scattering_stationary` : energy damping keeps the thermal state.
* `scattering_number` : but the average of any function of the number of atoms never changes. So energy
  damping alone does not bring the field to the thermal state at a chemical potential.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Finset Filter
open Complex (I)
open scoped ContDiff ComplexConjugate ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [Fintype ι] [DecidableEq ι]

/-! ## A. The projected equation -/

omit [DecidableEq ι] in
theorem contDiff_number : ContDiff ℝ 1 (number : (ι → ℂ) → ℝ) := by
  rw [number_eq_weighted]
  exact (temperate_weighted _).1.of_le (by simp)

omit [DecidableEq ι] in
/-- Only a bounded set of fields has at most `r` atoms. -/
theorem isBounded_number_le (r : ℝ) : Bornology.IsBounded {c : ι → ℂ | number c ≤ r} := by
  refine (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := √r)).subset fun c hc => ?_
  have hc' : number c ≤ r := hc
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (sqrt_nonneg r)]
  intro i
  refine le_sqrt_of_sq_le (le_trans ?_ hc')
  exact single_le_sum (f := fun i => ‖c i‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)

namespace Modes

variable (F : Modes ν ι)

/-- **The projected Gross-Pitaevskii equation has one solution for all times from every field**, it
conserves the energy and the number of atoms, and it keeps volumes in the space of amplitudes. This
holds for either sign of `g`. -/
theorem exists_projected_flow (hbar : ℝ) : ∃ Φ : ℝ → (ι → ℂ) → ι → ℂ,
    (∀ c, Φ 0 c = c ∧ F.Solves hbar fun t => Φ t c) ∧
    (∀ t c, F.energy (Φ t c) = F.energy c ∧ number (Φ t c) = number c) ∧
    (∀ t, MeasurePreserving (Φ t) volume volume) ∧
    ∀ α : ℝ → ι → ℂ, F.Solves hbar α → ∀ t, α t = Φ t (α 0) := by
  have hE := F.temperate_energy
  obtain ⟨Φ, hΦ, hn, hm, hu⟩ := exists_flow (μ := (volume : Measure (ι → ℂ)))
    ((temperate_hamiltonField hbar hE).1.of_le (by simp)) contDiff_number
    (divergence_hamiltonField hbar hE)
    (fun c => along_hamiltonField_number hbar (differentiable_of_temperate hE c)
      fun θ => F.energy_phase θ c) isBounded_number_le
  have hs : ∀ c, F.Solves hbar fun t => Φ t c := fun c t i => by
    have h := hasDerivAt_pi.1 (hΦ.deriv c t) i
    rwa [hamiltonField, F.conjGrad_energy] at h
  refine ⟨Φ, fun c => ⟨hΦ.zero c, hs c⟩, fun t c => ⟨?_, hn t c⟩, hm, fun α hα =>
    hu α fun t => hα.hasDerivAt F t⟩
  have := F.energy_conserved (hs c) t 0
  rwa [hΦ.zero] at this

/-- The thermal state of the classical field as a measure, `e^{-K/kT}/Z`. -/
noncomputable def gibbs (kT : ℝ) : Measure (ι → ℂ) :=
  volume.withDensity fun c =>
    ENNReal.ofReal (exp (-(kT⁻¹ * F.energy c)) / partition volume fun c => kT⁻¹ * F.energy c)

/-- The thermal state is a probability distribution: the partition function is finite. -/
theorem isProbabilityMeasure_gibbs (hF : F.Stable) {kT : ℝ} (hT : 0 < kT) :
    IsProbabilityMeasure (F.gibbs kT) := by
  have hU := F.confined hF hT
  have hZ := hU.partition_pos (μ := (volume : Measure (ι → ℂ)))
  refine ⟨?_⟩
  rw [gibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hU.integrable_exp.div_const _)
      (Eventually.of_forall fun c => by positivity), integral_div]
  change ENNReal.ofReal (partition volume _ / partition volume _) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- **The projected equation keeps the thermal state exactly.** `Φ` is any map that keeps the energy and
the volume, such as the motion for a time `t` in `exists_projected_flow`. -/
theorem measurePreserving_gibbs (kT : ℝ) {Φ : (ι → ℂ) → ι → ℂ} (hE : ∀ c, F.energy (Φ c) = F.energy c)
    (hΦ : MeasurePreserving Φ volume volume) :
    MeasurePreserving Φ (F.gibbs kT) (F.gibbs kT) := by
  have hc : Continuous F.energy := (differentiable_of_temperate F.temperate_energy).continuous
  have hm : Measurable fun c => ENNReal.ofReal (exp (-(kT⁻¹ * F.energy c)) /
      partition volume fun c => kT⁻¹ * F.energy c) := by
    have : Measurable F.energy := hc.measurable
    fun_prop
  refine ⟨hΦ.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hΦ.measurable hA, gibbs, withDensity_apply _ (hΦ.measurable hA),
    withDensity_apply _ hA, ← hΦ.setLIntegral_comp_preimage hA hm]
  simp only [hE]

end Modes

/-! ## B. Noise that turns phases -/

/-- The direction `i A c` in the space of amplitudes, for a matrix `A`. -/
noncomputable def phaseKick (A : Matrix ι ι ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap ((I • Matrix.toLin' A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)).restrictScalars ℝ)

theorem phaseKick_apply (A : Matrix ι ι ℂ) (c : ι → ℂ) (i : ι) :
    phaseKick A c i = I * ∑ j, A i j * c j := by
  simp [phaseKick, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- Turning phases conserves the number of atoms, for Hermitian `A`. -/
theorem sum_conj_phaseKick {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ι → ℂ) :
    ∑ i, (conj (c i) * phaseKick A c i).re = 0 := by
  have hr : conj (∑ i, ∑ j, conj (c i) * (A i j * c j)) = ∑ i, ∑ j, conj (c i) * (A i j * c j) := by
    simp only [map_sum, map_mul, Complex.conj_conj]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have : conj (A j i) = A i j := hA.apply i j
    rw [this]; ring
  have e : ∑ i, (conj (c i) * phaseKick A c i).re =
      (I * ∑ i, ∑ j, conj (c i) * (A i j * c j)).re := by
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [phaseKick_apply, mul_left_comm, mul_sum]
  rw [e, Complex.I_mul_re, Complex.conj_eq_iff_im.1 hr, neg_zero]

theorem divergence_phaseKick {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ι → ℂ) :
    divergence (fun c => phaseKick A c) c = 0 := by
  rw [divergence_modes, (phaseKick A).hasFDerivAt.fderiv]
  refine sum_eq_zero fun i _ => ?_
  have h1 : (A i i).im = 0 := Complex.conj_eq_iff_im.1 (hA.apply i i)
  have e : ∀ z : ℂ, phaseKick A (Pi.single i z) i = I * (A i i * z) := fun z => by
    rw [phaseKick_apply, sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [unitDir, e, Bool.false_eq_true, ite_false, ite_true]
  simp [h1]

variable {κ : Type*} [Fintype κ]

/-- Energy damping: damping and noise along `i Aₖ c`, with strengths `Dₖ` and friction `Dₖ/kT`. -/
noncomputable def scattering (hbar kT : ℝ) (A : κ → Matrix ι ι ℂ) (D : κ → ℝ) (K : (ι → ℂ) → ℝ) :
    Dynamics κ (ι → ℂ) where
  stream := hamiltonField hbar K
  dir k c := phaseKick (A k) c
  friction k := kT⁻¹ * D k
  noise := D

variable {K : (ι → ℂ) → ℝ} {A : κ → Matrix ι ι ℂ} {D : κ → ℝ}

omit [Fintype κ] in
theorem scattering_regular (hbar kT : ℝ) (hA : ∀ k, (A k).IsHermitian) (hK : K.HasTemperateGrowth) :
    (scattering hbar kT A D K).Regular K where
  stream_growth := temperate_hamiltonField hbar hK
  stream_div := divergence_hamiltonField hbar hK
  stream_energy := along_hamiltonField hbar K
  dir_growth k := (phaseKick (A k)).hasTemperateGrowth
  dir_div k := divergence_phaseKick (hA k)

/-- Energy damping keeps the thermal state `e^{-K/kT}`. -/
theorem scattering_stationary (hbar kT : ℝ) (hA : ∀ k, (A k).IsHermitian) (hK : K.HasTemperateGrowth)
    (c : ι → ℂ) : (scattering hbar kT A D K).fokkerPlanck K (weight kT⁻¹ K) c = 0 :=
  fokkerPlanck_gibbs (scattering_regular hbar kT hA hK) hK (fun _ => rfl) c

/-- **Energy damping alone never thermalises the number of atoms**: the average of any function of that
number stays what it was. -/
theorem scattering_number (hbar : ℝ) {kT : ℝ} (hT : 0 < kT) (hA : ∀ k, (A k).IsHermitian)
    (hU : Confined fun c => kT⁻¹ * K c) (hθ : ∀ (θ : ℝ) c, K (fun i => Complex.exp (θ * I) * c i) = K c)
    {f : ℝ → ℝ} (hf : f.HasTemperateGrowth) {h : ℝ → (ι → ℂ) → ℝ}
    (hh : IsSolution (scattering hbar kT A D K) (fun c => kT⁻¹ * K c) h) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) :
    ∫ c, f (number c) * h s c * exp (-(kT⁻¹ * K c)) = ∫ c, f (number c) * h t c * exp (-(kT⁻¹ * K c)) := by
  have hK := temperate_of_confined (inv_pos.2 hT).ne' hU
  have hKd := differentiable_of_temperate hK
  have hreg := scattering_regular (D := D) hbar kT hA hK
  have tN : (number : (ι → ℂ) → ℝ).HasTemperateGrowth := by
    rw [number_eq_weighted]; exact temperate_weighted _
  have dN := differentiable_of_temperate tN
  have slope : ∀ (X : (ι → ℂ) → ι → ℂ) c, along X number c = 0 →
      along X (fun c => f (number c)) c = 0 := fun X c h0 => by
    have h1 : HasFDerivAt (fun c => f (number c)) (deriv f (number c) • fderiv ℝ number c) c :=
      ((differentiable_of_temperate hf) (number c)).hasDerivAt.comp_hasFDerivAt c (dN c).hasFDerivAt
    rw [along] at h0
    rw [along, h1.fderiv, smul_apply, h0, smul_zero]
  refine average_const (μ := (volume : Measure (ι → ℂ))) hU
    { stream_growth := hreg.stream_growth
      stream_div := hreg.stream_div
      stream_energy := fun c => by rw [along_const_mul _ (hKd c), hreg.stream_energy, mul_zero]
      dir_growth := hreg.dir_growth
      dir_div := hreg.dir_div } (hf.comp tN)
    (fun c => slope _ c (along_hamiltonField_number hbar (hKd c) fun θ => hθ θ c))
    (fun k c => slope _ c ?_) hh hs ht
  rw [along, number_eq_weighted, fderiv_weighted]
  simp only [one_mul]
  rw [show ∑ i, (conj (c i) * (scattering hbar kT A D K).dir k c i).re = 0 from
    sum_conj_phaseKick (hA k) c, mul_zero]

end PhyslibColdAtoms.ClassicalField
