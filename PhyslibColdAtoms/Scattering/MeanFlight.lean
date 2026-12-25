/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SpaceEnergy

/-!
# Every start of a collision has exactly one solution

## Overview

`IsMeanFlight` says what a solution `Φ(t)` of the equation of motion `i ∂Φ/∂t = c (-Δ + U) Φ` is for a wave function
that is only square integrable. It is continuous in time in the mean square, the equation holds on average over smooth
functions beyond the core, and the mean over any stretch of time vanishes at the core: it is a limit of smooth
functions that are zero near the core, together with their slopes. For every potential with a hard core and a tail,
every start has exactly one solution.

## Key results

* `VanishesAtCore` : a wave function that vanishes at the core in the mean.
* `LongTail.IsMeanFlight` : a solution in the mean square.
* `LongTail.existsUnique_meanFlight` : **every start has exactly one solution**.
* `LongTail.exists_flow` : the solutions form a unitary flow: linear in the start, no atoms are lost, and times add up.

## Hypotheses

The potential is bounded beyond the core and depends on the distance alone. The solution is one in the mean square:
that it is continuous in space for a given start is not shown. `FlightsInFlow` compares it with the solutions that
are known point by point.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff ComplexConjugate

/-- A wave function that **vanishes at the core in the mean**: it is a limit of test functions beyond the core, and
their slopes converge in the mean square too. -/
def VanishesAtCore {c : ℝ} (X : Waves c) : Prop :=
  ∃ ζ : ℕ → testFunctions c, Tendsto (fun n => ((memLp_test (ζ n)).toLp _ : Waves c)) atTop (𝓝 X) ∧
    ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → ∀ m, N ≤ m → slopeSq (ζ n - ζ m : testFunctions c) ≤ ε

/-- **A solution of the equation of motion in the mean square**, `i ∂Φ/∂t = c (-Δ + U) Φ` beyond the core, with
`c = ħ/2m_r`. It is continuous in time, the equation holds on average over smooth functions `ζ`, and its mean over
any stretch of time vanishes at the core. -/
structure LongTail.IsMeanFlight (L : LongTail) (c : ℝ) (Φ : ℝ → Waves L.core) : Prop where
  continuous : Continuous Φ
  equation : ∀ ζ, IsTestInSpace L.core ζ → ∀ t, HasDerivAt (fun t => ∫ x, ζ x • Φ t x ∂(beyondCore L.core))
    (-(Complex.I * c) * ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • Φ t x ∂(beyondCore L.core)) t
  core : ∀ a b, VanishesAtCore (∫ s in a..b, Φ s)

namespace LongTail

variable {L : LongTail} {c : ℝ}

lemma energy_eq_slope (ζ : testFunctions L.core) : L.energyOn.energy ζ = slopeSq ζ + ∫ x, L.lifted ‖x‖ * ‖(ζ : Space3 → ℂ) x‖ ^ 2 := by
  show (⟪(memLp_energyOf L.lifted_boundedBy ζ).toLp _, (memLp_test ζ).toLp _⟫_ℂ).re = _
  rw [← inner_conj_symm, inner_energyOf_self L.lifted_boundedBy, Complex.conj_ofReal, Complex.ofReal_re]

lemma slope_le_energy (ζ : testFunctions L.core) : slopeSq ζ ≤ L.energyOn.energy ζ := by
  rw [energy_eq_slope]
  have : 0 ≤ ∫ x, L.lifted ‖x‖ * ‖(ζ : Space3 → ℂ) x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (zero_le_one.trans (L.one_le_lifted _)) (sq_nonneg _)
  linarith

lemma energy_le_slope (ζ : testFunctions L.core) :
    L.energyOn.energy ζ ≤ slopeSq ζ + (2 * L.bound + 1) * ‖((memLp_test ζ).toLp _ : Waves L.core)‖ ^ 2 := by
  rw [energy_eq_slope, integral_sq_test, ← integral_const_mul]
  refine add_le_add le_rfl (integral_mono ?_ ((integrable_sq_test ζ).const_mul _) fun x => ?_)
  · exact (integrable_sq_test ζ).bdd_mul (L.lifted_boundedBy.meas.comp measurable_norm).aestronglyMeasurable
      (ae_of_all _ fun x => L.lifted_boundedBy.abs_le _)
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (L.lifted_boundedBy.abs_le _)) (sq_nonneg _)

lemma isLimit_iff_vanishes (X : Waves L.core) : L.energyOn.IsLimit X ↔ VanishesAtCore X := by
  constructor
  · rintro ⟨z, h1, h2⟩
    refine ⟨z, h1, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h2 ε hε
    exact ⟨N, fun n hn m hm => (slope_le_energy _).trans (hN n hn m hm)⟩
  · rintro ⟨z, h1, h2⟩
    refine ⟨z, h1, fun ε hε => ?_⟩
    have hb := L.bound_nonneg
    obtain ⟨N, hN⟩ := h2 (ε / 2) (by positivity)
    obtain ⟨N', hN'⟩ := Metric.cauchySeq_iff.1 h1.cauchySeq (√(ε / 2 / (2 * L.bound + 1))) (Real.sqrt_pos.2 (by positivity))
    refine ⟨max N N', fun n hn m hm => (energy_le_slope _).trans ?_⟩
    have h3 := hN n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
    have h4 := hN' n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
    rw [dist_eq_norm] at h4
    have h5 : ((memLp_test (z n - z m)).toLp _ : Waves L.core) = (memLp_test (z n)).toLp _ - (memLp_test (z m)).toLp _ := rfl
    have h6 : ‖((memLp_test (z n - z m)).toLp _ : Waves L.core)‖ ^ 2 ≤ ε / 2 / (2 * L.bound + 1) := by
      rw [h5, ← Real.sq_sqrt (show 0 ≤ ε / 2 / (2 * L.bound + 1) by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) h4.le 2
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * L.bound + 1 by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h7
    linarith

/-- A real test function as a complex one. -/
def realTest {c : ℝ} {ζ : Space3 → ℝ} (h : IsTestInSpace c ζ) : testFunctions c :=
  ⟨fun x => (ζ x : ℂ), Complex.ofRealCLM.contDiff.comp h.smooth, h.compact.comp_left (g := ((↑) : ℝ → ℂ)) (by simp),
    (closure_mono (Function.support_comp_subset (g := ((↑) : ℝ → ℂ)) (by simp) ζ)).trans h.beyond⟩

lemma inner_test (ζ : testFunctions L.core) (X : Waves L.core) :
    ⟪L.energyOn.ι ζ, X⟫_ℂ = ∫ x, conj ((ζ : Space3 → ℂ) x) * X x ∂(beyondCore L.core) := by
  conv_lhs => rw [← Lp.toLp_coeFn X (Lp.memLp X)]
  exact inner_toLp (memLp_test ζ) (Lp.memLp X)

lemma inner_energy (ζ : testFunctions L.core) (X : Waves L.core) :
    ⟪L.energyOn.T ζ, X⟫_ℂ = ∫ x, conj (energyOf L.lifted ζ x) * X x ∂(beyondCore L.core) := by
  conv_lhs => rw [← Lp.toLp_coeFn X (Lp.memLp X)]
  exact inner_toLp (memLp_energyOf L.lifted_boundedBy ζ) (Lp.memLp X)

lemma inner_realTest {ζ : Space3 → ℝ} (h : IsTestInSpace L.core ζ) (X : Waves L.core) :
    ⟪L.energyOn.ι (realTest h), X⟫_ℂ = ∫ x, ζ x • X x ∂(beyondCore L.core) := by
  rw [inner_test]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [realTest])

lemma integrable_conj_mul {f : Space3 → ℂ} (hf : MemLp f 2 (beyondCore L.core)) (X : Waves L.core) :
    Integrable (fun x => conj (f x) * X x) (beyondCore L.core) := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) X
  refine h1.congr ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

lemma inner_energy_realTest {ζ : Space3 → ℝ} (h : IsTestInSpace L.core ζ) (X : Waves L.core) :
    ⟪L.energyOn.T (realTest h) - ((L.bound + 1 : ℝ) : ℂ) • L.energyOn.ι (realTest h), X⟫_ℂ =
      ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • X x ∂(beyondCore L.core) := by
  rw [inner_sub_left, inner_smul_left, inner_test, inner_energy, Complex.conj_ofReal, ← integral_const_mul,
    ← integral_sub (integrable_conj_mul (memLp_energyOf L.lifted_boundedBy _) X)
      ((integrable_conj_mul (memLp_test _) X).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : (Δ (realTest h : Space3 → ℂ)) x = ((Δ ζ) x : ℂ) :=
    ContDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM) (h.smooth.contDiffAt.of_le (by simp))
  have h2 : (realTest h : Space3 → ℂ) x = (ζ x : ℂ) := rfl
  simp only [energyOf, h1, h2, lifted, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.real_smul]
  push_cast; ring

/-- Every test function is made of two real ones. -/
lemma exists_real_parts {c : ℝ} (ζ : testFunctions c) : ∃ (a b : Space3 → ℝ) (ha : IsTestInSpace c a) (hb : IsTestInSpace c b),
    ζ = realTest ha + Complex.I • realTest hb := by
  have key : ∀ l : ℂ →L[ℝ] ℝ, IsTestInSpace c fun x => l ((ζ : Space3 → ℂ) x) := fun l =>
    ⟨l.contDiff.comp ζ.2.1, ζ.2.2.1.comp_left (g := l) (map_zero l),
      (closure_mono (Function.support_comp_subset (map_zero l) _)).trans ζ.2.2.2⟩
  refine ⟨_, _, key Complex.reCLM, key Complex.imCLM, Subtype.ext (funext fun x => ?_)⟩
  show (ζ : Space3 → ℂ) x = ((((ζ : Space3 → ℂ) x).re : ℝ) : ℂ) + Complex.I * ((((ζ : Space3 → ℂ) x).im : ℝ) : ℂ)
  rw [mul_comm]; exact (Complex.re_add_im _).symm

/-- The equation on average over real functions gives the one over complex functions. -/
lemma equation_of_real {Φ : ℝ → Waves L.core} {t : ℝ}
    (h : ∀ ζ, IsTestInSpace L.core ζ → HasDerivAt (fun t => ∫ x, ζ x • Φ t x ∂(beyondCore L.core))
      (-(Complex.I * c) * ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • Φ t x ∂(beyondCore L.core)) t) (z : testFunctions L.core) :
    HasDerivAt (fun t => ⟪L.energyOn.ι z, Φ t⟫_ℂ)
      (-(Complex.I * c) * ⟪L.energyOn.T z - ((L.bound + 1 : ℝ) : ℂ) • L.energyOn.ι z, Φ t⟫_ℂ) t := by
  have h1 : ∀ ζ (hζ : IsTestInSpace L.core ζ), HasDerivAt (fun t => ⟪L.energyOn.ι (realTest hζ), Φ t⟫_ℂ)
      (-(Complex.I * c) * ⟪L.energyOn.T (realTest hζ) - ((L.bound + 1 : ℝ) : ℂ) • L.energyOn.ι (realTest hζ), Φ t⟫_ℂ) t :=
    fun ζ hζ => by
      simp only [inner_realTest hζ, inner_energy_realTest hζ]; exact h ζ hζ
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_real_parts z
  convert (h1 a ha).add ((h1 b hb).const_mul (-Complex.I)) using 1
  · funext t
    simp only [map_add, map_smul, inner_add_left, inner_smul_left, Complex.conj_I, Pi.add_apply]
  · simp only [map_add, map_smul, inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_I, smul_add]; ring

/-- A solution in the mean square is a motion with the energy of the two atoms. -/
theorem isMeanFlight_iff {Φ : ℝ → Waves L.core} : L.IsMeanFlight c Φ ↔ L.energyOn.IsMotion (L.bound + 1) c Φ := by
  constructor
  · intro h
    exact ⟨h.continuous, fun z t => equation_of_real (fun ζ hζ => h.equation ζ hζ t) z,
      fun a b => (isLimit_iff_vanishes _).2 (h.core a b)⟩
  · intro h
    refine ⟨h.continuous, fun ζ hζ t => ?_, fun a b => (isLimit_iff_vanishes _).1 (h.average a b)⟩
    have h1 := h.equation (realTest hζ) t
    simp only [inner_realTest hζ, inner_energy_realTest hζ] at h1
    exact h1

/-- **Every start has exactly one solution.** For every potential with a hard core and a tail, and every
square-integrable wave function `φ`, one solution of the equation of motion in the mean square starts as `φ`. -/
theorem existsUnique_meanFlight (L : LongTail) (hc : c ≠ 0) (φ : Waves L.core) : ∃! Φ, L.IsMeanFlight c Φ ∧ Φ 0 = φ := by
  obtain ⟨U, h0, -, -, hU⟩ := EnergyOn.exists_motion L.energyOn (L.bound + 1) hc
  refine ⟨fun t => U t φ, ⟨isMeanFlight_iff.2 (hU φ), h0 φ⟩, fun Φ ⟨h1, h2⟩ => funext fun t => ?_⟩
  exact (isMeanFlight_iff.1 h1).eq_of_start (hU φ) hc (a := 0) (by rw [h2, h0]) t

/-- **The flow of all solutions**: one linear map for each time, which keeps the number of atoms. -/
theorem exists_flow (L : LongTail) (hc : c ≠ 0) : ∃ U : ℝ → Waves L.core →L[ℂ] Waves L.core, (∀ φ, U 0 φ = φ) ∧
    (∀ s t φ, U s (U t φ) = U (s + t) φ) ∧ (∀ t φ, ‖U t φ‖ = ‖φ‖) ∧ ∀ φ, L.IsMeanFlight c fun t => U t φ := by
  obtain ⟨U, h0, ha, hn, hU⟩ := EnergyOn.exists_motion L.energyOn (L.bound + 1) hc
  exact ⟨U, h0, ha, hn, fun φ => isMeanFlight_iff.2 (hU φ)⟩

end LongTail
end PhyslibColdAtoms.Scattering
