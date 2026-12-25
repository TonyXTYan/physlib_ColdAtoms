/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PairMotion

/-!
# What is done to one atom of a pair commutes with what is done to the other

## Overview

The place of the first atom commutes with the momentum of the second one. For the operators `atPlace` this needs a proof: the spread of the places of one atom doesn't change when the packet gets a phase that
depends on the momentum of the other atom alone.

## Key results

* `atPlace_mult_comm` : **the place of one atom commutes with the momentum of the other.**

## Hypotheses

Bounded functions of the place, and phases that are measurable functions of the momentum.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

section Place

variable {S S₁ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]

/-- How the places `p x` of a packet are spread. -/
noncomputable def placeSpread (p : S → S₁) (f : Packet S) : Measure S₁ := (volume.withDensity fun x => ENNReal.ofReal (‖inSpace f x‖ ^ 2)).map p

lemma isFinite_spread (f : Packet S) : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (‖inSpace f x‖ ^ 2)) :=
  isFiniteMeasure_withDensity_ofReal (integrable_norm_sq_packet (inSpace f)).2

omit [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [BorelSpace S₁] in
lemma integral_placeSpread {p : S → S₁} (mp : Measurable p) (f : Packet S) {g : S₁ → ℂ} (hg : Tame g) :
    ∫ y, g y ∂(placeSpread p f) = ∫ x, g (p x) * (conj (inSpace f x) * inSpace f x) := by
  rw [placeSpread, integral_map mp.aemeasurable hg.meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ ((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const 2).ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.real_smul]
  push_cast; ring

/-- **A phase that the shifts don't see leaves the spread of the places alone.** `q` is the transpose of `p`, so a shift of the momentum by `q η` belongs to the places `p x`. -/
lemma placeSpread_phase {p : S → S₁} (mp : Measurable p) {q : S₁ → S} (hpq : ∀ η x, ⟪q η, x⟫_ℝ = ⟪η, p x⟫_ℝ) {Θ : S → ℝ} (mΘ : Measurable Θ) (hΘ : ∀ η κ, Θ (κ - (2 * Real.pi)⁻¹ • q η) = Θ κ) (f : Packet S) :
    placeSpread p (mult (fun κ => ph (Θ κ)) f) = placeSpread p f := by
  have := isFinite_spread f
  have := isFinite_spread (mult (fun κ => ph (Θ κ)) f)
  have : IsFiniteMeasure (placeSpread p f) := by unfold placeSpread; infer_instance
  have : IsFiniteMeasure (placeSpread p (mult (fun κ => ph (Θ κ)) f)) := by unfold placeSpread; infer_instance
  have t : Tame fun κ => ph (Θ κ) := tame_ph mΘ
  have key : ∀ (h : Packet S) η, charFun (placeSpread p h) η = ⟪h, shift ((2 * Real.pi)⁻¹ • q η) h⟫_ℂ := fun h η => by
    have t1 : Tame fun y : S₁ => ph ⟪η, y⟫_ℝ := tame_ph (by fun_prop)
    have e1 : charFun (placeSpread p h) η = ∫ y, ph ⟪η, y⟫_ℝ ∂(placeSpread p h) := by rw [charFun_apply]; simp only [ph, real_inner_comm]
    rw [e1, integral_placeSpread mp h t1, ← inSpace.inner_map_map, inSpace_shift, inner_mult (tame_ph (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [real_inner_smul_left, hpq, ← mul_assoc (2 * Real.pi), mul_inv_cancel₀ (by positivity), one_mul]
  refine Measure.ext_of_charFun (funext fun η => ?_)
  rw [key, key, shift_mult t]
  simp only [hΘ]
  rw [inner_mult_left t, mult_mult t.conj t]
  have e : (fun κ => conj (ph (Θ κ)) * ph (Θ κ)) = fun _ => 1 := funext fun κ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_ph]; norm_num
  rw [e, mult_one]

/-- **The place of one atom commutes with the momentum of the other**, for phases of the momentum. -/
theorem atPlace_mult_comm {p : S → S₁} (cp : Continuous p) (hp : ∀ (a : ℝ) x, p (a • x) = a • p x) {q : S₁ → S} (hpq : ∀ η x, ⟪q η, x⟫_ℝ = ⟪η, p x⟫_ℝ) {Θ : S → ℝ} (mΘ : Measurable Θ)
    (hΘ : ∀ η κ, Θ (κ - (2 * Real.pi)⁻¹ • q η) = Θ κ) {g : S₁ → ℂ} (hg : Tame g) (T : ℝ) : Commute (atPlace (fun x => g (p x)) T) (mult fun κ => ph (Θ κ)) := by
  have t : Tame fun κ => ph (Θ κ) := tame_ph mΘ
  have tg : Tame fun x => g (p x) := hg.comp cp.measurable
  have cancel : ∀ f, mult (fun κ => conj (ph (Θ κ))) (mult (fun κ => ph (Θ κ)) f) = f := fun f => by
    rw [mult_mult t.conj t]
    have e : (fun κ => conj (ph (Θ κ)) * ph (Θ κ)) = fun _ => 1 := funext fun κ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_ph]; norm_num
    rw [e, mult_one]
  have cancel' : ∀ f, mult (fun κ => ph (Θ κ)) (mult (fun κ => conj (ph (Θ κ))) f) = f := fun f => by
    rw [mult_mult t t.conj]
    have e : (fun κ => ph (Θ κ) * conj (ph (Θ κ))) = fun _ => 1 := funext fun κ => by rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_ph]; norm_num
    rw [e, mult_one]
  have form : ∀ f, ⟪f, atPlace (fun x => g (p x)) T f⟫_ℂ = ∫ y, g ((2 * Real.pi / T) • y) ∂(placeSpread p f) := fun f => by
    rw [inner_atPlace tg, integral_placeSpread cp.measurable f (hg.scaled _)]
    simp only [hp]
  have same : mult (fun κ => conj (ph (Θ κ))) ∘L atPlace (fun x => g (p x)) T ∘L mult (fun κ => ph (Θ κ)) = atPlace (fun x => g (p x)) T := by
    refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).1 fun f => ?_)
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [← inner_conj_symm, ← inner_mult_left t, form, placeSpread_phase cp.measurable hpq mΘ hΘ, ← form, inner_conj_symm]
  refine ContinuousLinearMap.ext fun f => ?_
  have h := congrArg (mult fun κ => ph (Θ κ)) (DFunLike.congr_fun same f)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [cancel'] at h
  exact h

end Place

end PhyslibColdAtoms.Scattering
