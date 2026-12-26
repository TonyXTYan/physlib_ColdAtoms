/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SelectionEdge
import PhyslibColdAtoms.Scattering.TransverseRegion

/-!
# Local momentum windows and uncertainty in total momentum

## Overview

Both stations use the same two windows and a reference total momentum `P₀` chosen in
advance. Each station infers the relative momentum from its own atom. When the actual
total momentum is `P`, the two inferred momenta differ by exactly `P - P₀`, whatever
the mass ratio. Only a crossing of a window boundary can cause the flags to disagree.

## Key results

* `TwoMasses.acceptA_split` and `TwoMasses.acceptB_split` recover the same union
  of windows when the total momentum is known.
* `TwoMasses.oneSided_mass_le` bounds the mass of pairs admitted on just one side
  by `B (π / 48) ‖P - P₀‖` for a relative momentum density bounded above by `B`.
* `TwoMasses.mean_oneSided_mass_le` replaces the error in total momentum by its
  mean norm. No independence of total and relative momenta is needed.

## Hypotheses

The windows are open balls of radius `1/32` about the two transverse momenta.
The mass bound applies at each fixed total momentum, with a probability
interpretation for a normalised nonnegative conditional density. The mean bound
needs jointly measurable densities, a uniform bound and finite mean drift. A flag only
distinguishes the union from its complement. The bound concerns neither detector
losses nor the coherence of modes admitted on both sides.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Metric

/-- One flag for the union, without resolving which ball contains the momentum. -/
noncomputable def transverseWindows : Set Space3 :=
  transverseRegion ∪ swapTransverse '' transverseRegion

/-- The union is measurable, so its full weight can be counted before detection. -/
lemma measurableSet_transverseWindows : MeasurableSet transverseWindows := by
  rw [transverseWindows, transverseRegion_image]
  exact measurableSet_transverseRegion.union measurableSet_ball

/-- Removing the boundary of a ball leaves the volume of every crossing set unchanged. -/
theorem edgeArea_ball (c : Space3) {r : ℝ} (hr : 0 ≤ r) :
    EdgeArea (ball c r) (8 * r ^ 2 * unitBall) := by
  have h : ball c r =ᵐ[volume] closedBall c r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume c r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  intro a
  refine le_trans (le_of_eq (measure_congr ?_)) (edgeArea_closedBall c hr a)
  filter_upwards [h, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h] with k hk ha
  simp only [hk, ha]

/-- Crossing the union requires crossing at least one of the two edges. -/
theorem EdgeArea.union {D E : Set Space3} {β γ : ℝ}
    (hD : EdgeArea D β) (hE : EdgeArea E γ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    EdgeArea (D ∪ E) (β + γ) := by
  intro a
  have sub : {k | ¬(k + a ∈ D ∪ E ↔ k ∈ D ∪ E)} ⊆
      {k | ¬(k + a ∈ D ↔ k ∈ D)} ∪ {k | ¬(k + a ∈ E ↔ k ∈ E)} := by
    intro k
    simp only [mem_ofPred_eq, mem_union]
    tauto
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add (hD a) (hE a)))

/-- The sum of the two open-ball bounds is `π/48` in the shell beam's units. -/
theorem edgeArea_transverseWindows : EdgeArea transverseWindows (Real.pi / 48) := by
  have hu : unitBall = Real.pi * 4 / 3 := by
    rw [unitBall, Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have h : Real.pi / 48 = 8 * (1 / 32 : ℝ) ^ 2 * unitBall + 8 * (1 / 32 : ℝ) ^ 2 * unitBall := by
    rw [hu]
    ring
  rw [h, transverseWindows, transverseRegion_image, transverseRegion]
  have := unitBall_nonneg
  exact (edgeArea_ball _ (by norm_num)).union (edgeArea_ball _ (by norm_num))
    (by positivity) (by positivity)

namespace TwoMasses

variable (M : TwoMasses)

/-- Alice uses her own momentum and the agreed total momentum. -/
def acceptA (P₀ p₁ : Space3) : Prop := p₁ - M.μ₁ • P₀ ∈ transverseWindows

/-- Bob uses his own momentum and the same agreed total momentum. -/
def acceptB (P₀ p₂ : Space3) : Prop := M.μ₂ • P₀ - p₂ ∈ transverseWindows

/-- At the agreed total momentum Alice's test is exactly the relative momentum test. -/
theorem acceptA_split (P k : Space3) :
    M.acceptA P (M.split (P, k)).1 ↔ k ∈ transverseWindows := by
  simp [acceptA, split]

/-- At the agreed total momentum Bob's test is exactly the relative momentum test. -/
theorem acceptB_split (P k : Space3) :
    M.acceptB P (M.split (P, k)).2 ↔ k ∈ transverseWindows := by
  simp [acceptB, split]

/-- Relative momenta for which precisely one station admits its atom. -/
def oneSided (P₀ P : Space3) : Set Space3 :=
  {k | ¬(M.acceptA P₀ (M.split (P, k)).1 ↔ M.acceptB P₀ (M.split (P, k)).2)}

/-- At a known total momentum there are no one-sided admissions. -/
theorem oneSided_self (P : Space3) : M.oneSided P P = ∅ := by
  ext k
  simp [oneSided, M.acceptA_split, M.acceptB_split]

/-- In Bob's inferred coordinates Alice's window test is shifted by `P - P₀`. -/
theorem oneSided_eq (P₀ P : Space3) :
    M.oneSided P₀ P = (fun k => k + M.μ₂ • (P₀ - P)) ⁻¹'
      {x | ¬(x + (P - P₀) ∈ transverseWindows ↔ x ∈ transverseWindows)} := by
  have hμ : M.μ₁ = 1 - M.μ₂ := by linarith [M.μ_add]
  ext k
  have hA : M.μ₁ • P + k - M.μ₁ • P₀ = k + M.μ₂ • (P₀ - P) + (P - P₀) := by
    rw [hμ]
    module
  have hB : M.μ₂ • P₀ - (M.μ₂ • P - k) = k + M.μ₂ • (P₀ - P) := by module
  simp only [oneSided, acceptA, acceptB, split, hA, hB, mem_ofPred_eq, mem_preimage]

/-- The disagreement event is measurable for each actual momentum. -/
lemma measurableSet_oneSided (P₀ P : Space3) : MeasurableSet (M.oneSided P₀ P) := by
  rw [M.oneSided_eq]
  exact (measurableSet_crossing measurableSet_transverseWindows _).preimage (measurable_add_const _)

/-- The set of disagreements grows at most linearly with the total momentum error. -/
theorem oneSided_volume_le (P₀ P : Space3) :
    volume (M.oneSided P₀ P) ≤ ENNReal.ofReal (Real.pi / 48 * ‖P - P₀‖) := by
  rw [M.oneSided_eq, measure_preimage_add_right]
  exact edgeArea_transverseWindows _

/-- At fixed total momentum a bound on the relative momentum density controls the
mass admitted by just one station. -/
theorem oneSided_mass_le (P₀ P : Space3) {ρ : Space3 → ℝ} {B : ℝ}
    (hρ : Integrable ρ) (hb : ∀ᵐ k, ρ k ≤ B) (hB : 0 ≤ B) :
    (∫ k in M.oneSided P₀ P, ρ k) ≤ B * (Real.pi / 48) * ‖P - P₀‖ := by
  have hv := M.oneSided_volume_le P₀ P
  have hv' : volume.real (M.oneSided P₀ P) ≤ Real.pi / 48 * ‖P - P₀‖ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hv
  have hi : IntegrableOn (fun _ => B) (M.oneSided P₀ P) :=
    integrableOn_const (hv.trans_lt ENNReal.ofReal_lt_top).ne
  refine (integral_mono_ae hρ.integrableOn hi (ae_restrict_of_ae hb)).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hv' hB

/-- The mass admitted on just one side depends measurably on the total momentum. -/
lemma stronglyMeasurable_oneSided_mass (P₀ : Space3) {ρ : Space3 → Space3 → ℝ}
    (hm : Measurable (Function.uncurry ρ)) :
    StronglyMeasurable (fun P => ∫ k in M.oneSided P₀ P, ρ P k) := by
  have ha : MeasurableSet {x : Space3 × Space3 | M.acceptA P₀ (M.split x).1} :=
    measurableSet_transverseWindows.preimage
      (show Measurable (fun x : Space3 × Space3 => M.μ₁ • x.1 + x.2 - M.μ₁ • P₀) by fun_prop)
  have hb : MeasurableSet {x : Space3 × Space3 | M.acceptB P₀ (M.split x).2} :=
    measurableSet_transverseWindows.preimage
      (show Measurable (fun x : Space3 × Space3 => M.μ₂ • P₀ - (M.μ₂ • x.1 - x.2)) by fun_prop)
  have hs : MeasurableSet {x : Space3 × Space3 | x.2 ∈ M.oneSided P₀ x.1} := (ha.iff hb).compl
  have h : StronglyMeasurable (Function.uncurry
      (fun P => (M.oneSided P₀ P).indicator (ρ P))) := (hm.indicator hs).stronglyMeasurable
  simp_rw [← integral_indicator (M.measurableSet_oneSided P₀ _)]
  exact h.integral_prod_right

variable {ν : Measure Space3} {ρ : Space3 → Space3 → ℝ} {B : ℝ}

/-- Finite mean drift and a uniform bound on the conditional densities suffice for
integrability of the mass admitted by just one station. -/
theorem integrable_oneSided_mass (P₀ : Space3) (hm : Measurable (Function.uncurry ρ))
    (hi : ∀ᵐ P ∂ν, Integrable (ρ P)) (hb : ∀ᵐ P ∂ν, ∀ᵐ k, 0 ≤ ρ P k ∧ ρ P k ≤ B)
    (hB : 0 ≤ B) (hd : Integrable (fun P => ‖P - P₀‖) ν) :
    Integrable (fun P => ∫ k in M.oneSided P₀ P, ρ P k) ν := by
  refine (hd.const_mul (B * (Real.pi / 48))).mono'
    (M.stronglyMeasurable_oneSided_mass P₀ hm).aestronglyMeasurable ?_
  filter_upwards [hi, hb] with P hP hρ
  have h0 : 0 ≤ ∫ k in M.oneSided P₀ P, ρ P k :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hρ.mono fun _ h => h.1))
  rw [Real.norm_of_nonneg h0]
  exact M.oneSided_mass_le P₀ P hP (hρ.mono fun _ h => h.2) hB

/-- For a distribution of total momentum, the mean disagreement mass is at most
`B π/48` times the mean distance from the agreed total momentum. -/
theorem mean_oneSided_mass_le (P₀ : Space3) (hm : Measurable (Function.uncurry ρ))
    (hi : ∀ᵐ P ∂ν, Integrable (ρ P)) (hb : ∀ᵐ P ∂ν, ∀ᵐ k, 0 ≤ ρ P k ∧ ρ P k ≤ B)
    (hB : 0 ≤ B) (hd : Integrable (fun P => ‖P - P₀‖) ν) :
    (∫ P, ∫ k in M.oneSided P₀ P, ρ P k ∂volume ∂ν) ≤
      B * (Real.pi / 48) * ∫ P, ‖P - P₀‖ ∂ν := by
  rw [← integral_const_mul]
  refine integral_mono_ae (M.integrable_oneSided_mass P₀ hm hi hb hB hd)
    (hd.const_mul _) ?_
  filter_upwards [hi, hb] with P hP hρ
  exact M.oneSided_mass_le P₀ P hP (hρ.mono fun _ h => h.2) hB

end TwoMasses

end PhyslibColdAtoms.Scattering
