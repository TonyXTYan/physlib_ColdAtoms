/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AllPackets

/-!
# The start fixes the whole flight, for every square-integrable packet

## Overview

A solution that starts as a square-integrable free packet stays close to the packets on a range of energies that
come close to it. Each partial wave of the difference holds, at any time, no more atoms than over some stretch of
time long before. So the solution is the limit of these packets.

## Key results

* `lintegral_space` : an integral over space, first over the directions and then over the distance.
* `ae_eq_zero_of_partOf` : a square-integrable function without partial waves is zero.
* `LongTail.IsFlight.ae_eq_of_approx` : a solution is the limit of the solutions that come close to it.
* `LongTail.IsFlight.ae_eq_flight_of_start` : **no other solution starts as the same free packet**.
* `LongTail.IsFlight.ae_eq_flight_of_end` : **no other solution ends as the same free packet**.

## Hypotheses

Those of `AllPackets` for the potential, and those of `IsFlight` for the solution: it is continuous beyond the
core, vanishes at the core and holds a bounded number of atoms over any stretch of time. That the colliding
packet itself is continuous is not shown for every square-integrable amplitude.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal ComplexConjugate

/-! ## A. Squares over the directions and the distance -/

/-- **An integral over space**, first over the directions and then over the distance. -/
theorem lintegral_space {G : Space3 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ n : Direction, G (r • (n : Space3)) ∂solidAngle := by
  have hmp := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp
  rw [hd] at hmp
  rw [← lintegral_add_compl G (measurableSet_singleton (0 : Space3))]
  have h3 : ∫⁻ x in {(0 : Space3)}, G x = 0 := by
    rw [Measure.restrict_eq_zero.2 (by simp)]; simp
  rw [h3, zero_add, ← lintegral_subtype_comap (measurableSet_singleton _).compl]
  obtain ⟨H, hH⟩ : ∃ H : Direction × Ioi (0 : ℝ) → ℝ≥0∞, H = fun z => G ((z.2 : ℝ) • (z.1 : Space3)) := ⟨_, rfl⟩
  have hHm : Measurable H := by rw [hH]; exact hG.comp (by fun_prop)
  have h4 : ∀ x : ({(0)}ᶜ : Set Space3), G x = H (homeomorphUnitSphereProd Space3 x) := fun x => by
    have hx : ‖(x : Space3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [hH, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
      smul_smul, mul_inv_cancel₀ hx, one_smul]
  simp only [h4]
  have hin : Measurable fun r : Ioi (0 : ℝ) => ∫⁻ n, H (n, r) ∂(volume : Measure Space3).toSphere :=
    hHm.lintegral_prod_left'
  rw [hmp.lintegral_comp hHm, lintegral_prod_symm' _ hHm, Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hin, ← lintegral_subtype_comap measurableSet_Ioi]
  simp only [hH]
  rfl

lemma lintegral_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (hi : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)]
  exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma memLp_two_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hf).2 ⟨hf.norm.pow 2, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h
  rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

section Shell

variable {H : Space3 → ℂ} (hH : Measurable H)
include hH

lemma measurable_onSphere (r : ℝ) : Measurable fun n : Direction => H (r • (n : Space3)) :=
  hH.comp (by fun_prop)

/-- The size of a partial wave of any measurable function. -/
lemma enorm_partOf_sq_le (l : ℕ) (m : Direction) {r : ℝ} (hr : 0 < r) :
    ‖partOf l m H r‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * Real.pi) *
      (ENNReal.ofReal (r ^ 2) * ∫⁻ n : Direction, ‖H (r • (n : Space3))‖ₑ ^ 2 ∂solidAngle) := by
  by_cases h : ∫⁻ n : Direction, ‖H (r • (n : Space3))‖ₑ ^ 2 ∂solidAngle < ⊤
  · have h2 := memLp_two_of_lintegral (measurable_onSphere hH r).aestronglyMeasurable h
    have i2 := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
    have cl := continuous_legendre_axis l m
    have b1 : ∀ n : Direction, ‖H (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ)‖ ^ 2 ≤
        ‖H (r • (n : Space3))‖ ^ 2 := fun n => by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_legendre_axis_le l m n)
    have m1 := h2.aestronglyMeasurable.mul cl.aestronglyMeasurable
    have i3 : Integrable (fun n : Direction => ‖H (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ)‖ ^ 2)
        solidAngle := i2.mono' (m1.norm.pow 2) (ae_of_all _ fun n => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact b1 n)
    have i4 := ((memLp_two_iff_integrable_sq_norm m1).2 i3).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h3 := sq_norm_integral_le i4 i3
    rw [solidAngle_univ] at h3
    have h4 := integral_mono i3 i2 b1
    rw [lintegral_sq_eq i2, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [partOf, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    calc r ^ 2 * _ ≤ r ^ 2 * (4 * Real.pi * ∫ n : Direction, ‖H (r • (n : Space3))‖ ^ 2 ∂solidAngle) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (sq_nonneg _)
      _ = _ := by ring
  · rw [not_lt_top_iff.1 h, ENNReal.mul_top (by simpa using hr.ne'), ENNReal.mul_top (by simpa using Real.pi_pos)]
    exact le_top

/-- A partial wave holds at most `4π` times the mean square of the whole function. -/
lemma lintegral_sq_partOf_le (l : ℕ) (m : Direction) :
    ∫⁻ r in Ioi (0 : ℝ), ‖partOf l m H r‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * Real.pi) * ∫⁻ x, ‖H x‖ₑ ^ 2 := by
  rw [lintegral_space (hH.eNorm.pow_const 2), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_Ioi fun r hr => enorm_partOf_sq_le hH l m hr

/-- A square-integrable function is square integrable on nearly every sphere. -/
lemma ae_memLp_onSphere (h2 : ∫⁻ x, ‖H x‖ₑ ^ 2 < ⊤) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), MemLp (fun n : Direction => H (r • (n : Space3))) 2 solidAngle := by
  rw [lintegral_space (hH.eNorm.pow_const 2)] at h2
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2) * ∫⁻ n : Direction, ‖H (r • (n : Space3))‖ₑ ^ 2 ∂solidAngle := by
    refine (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2)).mul ?_
    exact Measurable.lintegral_prod_right' (f := fun z : ℝ × Direction => ‖H (z.1 • (z.2 : Space3))‖ₑ ^ 2)
      ((hH.comp (by fun_prop)).eNorm.pow_const 2)
  filter_upwards [ae_lt_top hm h2.ne, ae_restrict_mem measurableSet_Ioi] with r hr hr0
  refine memLp_two_of_lintegral (measurable_onSphere hH r).aestronglyMeasurable ?_
  by_contra h
  rw [not_lt_top_iff.1 h, ENNReal.mul_top (by simpa using (ne_of_gt hr0))] at hr
  exact lt_irrefl _ hr

/-- **A square-integrable function without partial waves is zero.** -/
theorem ae_eq_zero_of_partOf (h2 : ∫⁻ x, ‖H x‖ₑ ^ 2 < ⊤)
    (h0 : ∀ l m, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), partOf l m H r = 0) : H =ᵐ[volume] 0 := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense Direction
  have h1 : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ l, ∀ m ∈ S, partOf l m H r = 0 :=
    ae_all_iff.2 fun l => (ae_ball_iff hSc).2 fun m _ => h0 l m
  have h3 : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (r ^ 2) * ∫⁻ n : Direction, ‖H (r • (n : Space3))‖ₑ ^ 2 ∂solidAngle = 0 := by
    filter_upwards [h1, ae_memLp_onSphere hH h2, ae_restrict_mem measurableSet_Ioi] with r hr hL hr0
    have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr0)
    have hi := hL.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hall : ∀ (l : ℕ) (m : Direction),
        ∫ n : Direction, H (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle = 0 := by
      intro l
      have hc : Continuous fun m : Direction =>
          ∫ n : Direction, H (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle := by
        refine continuous_of_dominated (bound := fun n => ‖H (r • (n : Space3))‖)
          (fun m => hi.aestronglyMeasurable.mul (continuous_legendre_axis l m).aestronglyMeasurable)
          (fun m => ae_of_all _ fun n => ?_) hi.norm (ae_of_all _ fun n => ?_)
        · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_legendre_axis_le l m n)
        · exact continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_legendre l).comp
            (continuous_const.inner continuous_subtype_val)))
      refine fun m => hSd.induction (P := fun m => ∫ n : Direction, H (r • (n : Space3)) *
        (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle = 0) (fun m hm => ?_)
        (isClosed_eq hc continuous_const) m
      exact (mul_eq_zero.1 (hr l m hm)).resolve_left hr0'
    have h4 := ae_eq_zero_of_integral_legendre hall hL
    rw [lintegral_congr_ae (g := fun _ => 0) (by filter_upwards [h4] with n hn; rw [hn]; simp), lintegral_zero, mul_zero]
  have h5 : ∫⁻ x, ‖H x‖ₑ ^ 2 = 0 := by
    rw [lintegral_space (hH.eNorm.pow_const 2), lintegral_congr_ae h3, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff (hH.eNorm.pow_const 2)).1 h5] with x hx
  simpa using hx

lemma measurable_partOf (l : ℕ) (m : Direction) : Measurable (partOf l m H) := by
  refine Complex.measurable_ofReal.mul ?_
  have h1 : StronglyMeasurable fun z : ℝ × Direction => H (z.1 • (z.2 : Space3)) *
      ((legendre l (inner ℝ (z.2 : Space3) (m : Space3)) : ℝ) : ℂ) :=
    ((hH.comp (by fun_prop)).mul ((continuous_legendre_axis l m).measurable.comp measurable_snd)).stronglyMeasurable
  exact h1.integral_prod_right'.measurable

end Shell

lemma enorm_add_sq_le (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h, h, h, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [norm_add_le a b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]

/-! ## B. Solutions that come close to one function -/

namespace LongTail

variable {L : LongTail} {c : ℝ} {Ψ Φ : ℝ → Space3 → ℂ}

/-- A solution, continued by zero in the core. -/
noncomputable def wholeOf (L : LongTail) (Ψ : ℝ → Space3 → ℂ) (t : ℝ) : Space3 → ℂ := {x : Space3 | L.core < ‖x‖}.indicator (Ψ t)

namespace IsFlight

lemma measurable_wholeOf (h : L.IsFlight c Ψ) (t : ℝ) : Measurable (L.wholeOf Ψ t) := by
  have ho := measurableSet_beyond L.core
  have h1 := (h.continuousOn_place t).measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const ho
  convert h1 using 1
  funext x
  simp only [wholeOf, indicator, piecewise]

/-- Each partial wave of a solution holds at most `4π` times the atoms of the solution over some stretch of time. -/
lemma lintegral_sq_partOf_le (h : L.IsFlight c Ψ) (hc : c ≠ 0) {η : ℝ}
    (hs : ∃ s, ∀ t ∈ Icc s (s + 1), ∫ x in {x | L.core < ‖x‖}, ‖Ψ t x‖ ^ 2 ≤ η) (t : ℝ) (l : ℕ) (m : Direction) :
    ∫⁻ r in Ioi L.core, ‖partOf l m (Ψ t) r‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * Real.pi * η) := by
  have hr := h.isRadialFlight l m
  obtain ⟨s, hs⟩ := hs
  obtain ⟨M, hM⟩ := h.atoms s (s + 1)
  refine hr.lintegral_sq_le hc (locallyIntegrableOn_radial l) (fun r _ => radial_lower l r) ⟨s, fun t ht => ?_⟩ t
  exact (integral_sq_partOf_le L.core_nonneg (h.continuousOn_place t) (hM t ht).1 l m (hr.continuousOn_place t)).2.trans
    (mul_le_mul_of_nonneg_left (hs t ht) (by positivity))

lemma lintegral_wholeOf_lt_top (h : L.IsFlight c Ψ) (t : ℝ) : ∫⁻ x, ‖L.wholeOf Ψ t x‖ₑ ^ 2 < ⊤ := by
  obtain ⟨M, hM⟩ := h.atoms t t
  have h1 := (hM t ⟨le_rfl, le_rfl⟩).1
  have e : ∀ x, ‖L.wholeOf Ψ t x‖ₑ ^ 2 = {x : Space3 | L.core < ‖x‖}.indicator (fun x => ‖Ψ t x‖ₑ ^ 2) x := fun x => by
    by_cases hx : x ∈ {x : Space3 | L.core < ‖x‖}
    · rw [wholeOf, indicator_of_mem hx, indicator_of_mem hx]
    · rw [wholeOf, indicator_of_notMem hx, indicator_of_notMem hx]; simp
  simp only [e]
  rw [lintegral_indicator (measurableSet_beyond L.core), lintegral_sq_eq h1]
  exact ENNReal.ofReal_lt_top

/-- **A solution is the limit of solutions that come close to it at some times.** If for every `ε` some
solution comes within `ε` of `Ψ` over a stretch of time, and within `ε` of `G` at the time `t`, then `Ψ` is `G`
at the time `t`. -/
theorem ae_eq_of_approx (h : L.IsFlight c Ψ) (hc : c ≠ 0) {t : ℝ} {G : Space3 → ℂ} (hG : Measurable G)
    (hap : ∀ ε : ℝ, 0 < ε → ∃ Φ, L.IsFlight c Φ ∧ ∫⁻ x, ‖L.wholeOf Φ t x - G x‖ₑ ^ 2 ≤ ENNReal.ofReal ε ∧
      ∃ s, ∀ τ ∈ Icc s (s + 1), ∫ x in {x | L.core < ‖x‖}, ‖Ψ τ x - Φ τ x‖ ^ 2 ≤ ε) :
    L.wholeOf Ψ t =ᵐ[volume] G := by
  have hm : Measurable fun x => L.wholeOf Ψ t x - G x := (h.measurable_wholeOf t).sub hG
  have key : ∀ ε : ℝ, 0 < ε → ∃ A B : Space3 → ℂ, Measurable A ∧ Measurable B ∧ (∀ x, L.wholeOf Ψ t x - G x = A x + B x) ∧
      ∫⁻ x, ‖A x‖ₑ ^ 2 < ⊤ ∧ ∫⁻ x, ‖B x‖ₑ ^ 2 ≤ ENNReal.ofReal ε ∧
      ∀ l m, ∫⁻ r in Ioi (0 : ℝ), ‖partOf l m A r‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * Real.pi * ε) := by
    intro ε hε
    obtain ⟨Φ, hΦ, h1, h2⟩ := hap ε hε
    have hd := h.sub hΦ
    have ed : ∀ x, L.wholeOf (fun t x => Ψ t x - Φ t x) t x = L.wholeOf Ψ t x - L.wholeOf Φ t x := fun x => by
      by_cases hx : x ∈ {x : Space3 | L.core < ‖x‖}
      · simp only [wholeOf, indicator_of_mem hx]
      · simp only [wholeOf, indicator_of_notMem hx, sub_zero]
    refine ⟨L.wholeOf (fun t x => Ψ t x - Φ t x) t, fun x => L.wholeOf Φ t x - G x, hd.measurable_wholeOf t,
      (hΦ.measurable_wholeOf t).sub hG, fun x => by rw [ed]; ring, hd.lintegral_wholeOf_lt_top t, h1, fun l m => ?_⟩
    have hon : ∀ r : ℝ, 0 < r → ∀ n : Direction, (r • (n : Space3) ∈ {x : Space3 | L.core < ‖x‖} ↔ L.core < r) := fun r hr n => by
      rw [mem_ofPred_eq, norm_smul, norm_direction, Real.norm_of_nonneg hr.le, mul_one]
    have e1 : ∀ r ∈ Ioi (0 : ℝ), ‖partOf l m (L.wholeOf (fun t x => Ψ t x - Φ t x) t) r‖ₑ ^ 2 =
        (Ioi L.core).indicator (fun r => ‖partOf l m (fun x => Ψ t x - Φ t x) r‖ₑ ^ 2) r := fun r hr => by
      by_cases hcr : r ∈ Ioi L.core
      · rw [indicator_of_mem hcr, partOf, partOf]
        congr 3
        exact integral_congr_ae (ae_of_all _ fun n => by
          simp only [wholeOf, indicator_of_mem ((hon r hr n).2 hcr)])
      · have e2 : ∀ n : Direction, L.wholeOf (fun t x => Ψ t x - Φ t x) t (r • (n : Space3)) = 0 := fun n =>
          indicator_of_notMem (fun h => hcr ((hon r hr n).1 h)) _
        rw [indicator_of_notMem hcr, partOf]
        simp [e2]
    rw [setLIntegral_congr_fun measurableSet_Ioi e1]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator measurableSet_Ioi]
    exact hd.lintegral_sq_partOf_le hc h2 t l m
  have hfin : ∫⁻ x, ‖L.wholeOf Ψ t x - G x‖ₑ ^ 2 < ⊤ := by
    obtain ⟨A, B, mA, mB, e, hA, hB, -⟩ := key 1 one_pos
    simp only [e]
    refine (lintegral_mono fun x => enorm_add_sq_le (A x) (B x)).trans_lt ?_
    rw [lintegral_add_left ((mA.eNorm.pow_const 2).const_mul 2), lintegral_const_mul _ (mA.eNorm.pow_const 2),
      lintegral_const_mul _ (mB.eNorm.pow_const 2)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hA, ENNReal.mul_lt_top (by simp) (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  have h0 := ae_eq_zero_of_partOf hm hfin fun l m => ?_
  · filter_upwards [h0] with x hx
    exact sub_eq_zero.1 hx
  have hle : ∀ ε : ℝ, 0 < ε → ∫⁻ r in Ioi (0 : ℝ), ‖partOf l m (fun x => L.wholeOf Ψ t x - G x) r‖ₑ ^ 2 ≤
      ENNReal.ofReal (16 * Real.pi * ε) := by
    intro ε hε
    obtain ⟨A, B, mA, mB, e, hA, hB, hp⟩ := key ε hε
    have hB' := hB.trans_lt ENNReal.ofReal_lt_top
    have h1 : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ‖partOf l m (fun x => L.wholeOf Ψ t x - G x) r‖ₑ ^ 2 ≤
        2 * ‖partOf l m A r‖ₑ ^ 2 + 2 * ‖partOf l m B r‖ₑ ^ 2 := by
      filter_upwards [ae_memLp_onSphere mA hA, ae_memLp_onSphere mB hB'] with r hrA hrB
      have cl := (continuous_legendre_axis l m).aestronglyMeasurable (μ := solidAngle)
      have iA := (hrA.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).mul_bdd (c := 1) cl (ae_of_all _ fun n => norm_legendre_axis_le l m n)
      have iB := (hrB.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).mul_bdd (c := 1) cl (ae_of_all _ fun n => norm_legendre_axis_le l m n)
      have e1 : partOf l m (fun x => L.wholeOf Ψ t x - G x) r = partOf l m A r + partOf l m B r := by
        simp only [partOf, e, add_mul]
        rw [integral_add iA iB, mul_add]
      rw [e1]; exact enorm_add_sq_le _ _
    refine (lintegral_mono_ae h1).trans ?_
    have pA := (measurable_partOf mA l m).eNorm.pow_const 2
    have pB := (measurable_partOf mB l m).eNorm.pow_const 2
    rw [lintegral_add_left (pA.const_mul 2), lintegral_const_mul _ pA, lintegral_const_mul _ pB]
    have h2 := (_root_.PhyslibColdAtoms.Scattering.lintegral_sq_partOf_le mB l m).trans (mul_le_mul_right hB _)
    calc _ ≤ 2 * ENNReal.ofReal (4 * Real.pi * ε) + 2 * (ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal ε) := by
          gcongr
          exact hp l m
      _ = ENNReal.ofReal (16 * Real.pi * ε) := by
          have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          rw [← ENNReal.ofReal_mul (by positivity), e2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have h3 : ∫⁻ r in Ioi (0 : ℝ), ‖partOf l m (fun x => L.wholeOf Ψ t x - G x) r‖ₑ ^ 2 = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have h4 := hle (ε / (16 * Real.pi)) (by positivity)
    rw [mul_div_cancel₀ _ (by positivity : 16 * Real.pi ≠ 0), ENNReal.ofReal_coe_nnreal] at h4
    rwa [zero_add]
  filter_upwards [(lintegral_eq_zero_iff ((measurable_partOf hm l m).eNorm.pow_const 2)).1 h3] with r hr
  simpa using hr

lemma memLp_wholeOf (h : L.IsFlight c Ψ) (t : ℝ) : MemLp (L.wholeOf Ψ t) 2 :=
  memLp_two_of_lintegral (h.measurable_wholeOf t).aestronglyMeasurable (h.lintegral_wholeOf_lt_top t)

end IsFlight

/-! ## C. The start and the end fix the whole flight -/

/-- The mean square beyond the core. -/
private noncomputable def beyond (L : LongTail) : SquareIntegrable →L[ℂ] Lp ℂ 2 (volume.restrict {x : Space3 | L.core < ‖x‖}) :=
  LpToLpRestrictCLM Space3 ℂ ℂ (volume : Measure Space3) 2 {x : Space3 | L.core < ‖x‖}

private lemma norm_beyond_le (g : SquareIntegrable) : ‖beyond L g‖ ≤ ‖g‖ := norm_Lp_toLp_restrict_le _ g

private lemma norm_beyond_sq (g : SquareIntegrable) : ‖beyond L g‖ ^ 2 = ∫ x in {x : Space3 | L.core < ‖x‖}, ‖g x‖ ^ 2 := by
  have h1 : ‖beyond L g‖ ^ 2 = (inner ℂ (beyond L g) (beyond L g)).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, L2.inner_def]
  have h2 : ∫ x in {x : Space3 | L.core < ‖x‖}, inner ℂ (beyond L g x) (beyond L g x) =
      ∫ x in {x : Space3 | L.core < ‖x‖}, ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn (F := ℂ) (p := 2) (μ := (volume : Measure Space3)) ℂ {x : Space3 | L.core < ‖x‖} g] with x hx
    rw [show beyond L g x = g x from hx, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2, integral_complex_ofReal, Complex.ofReal_re]

variable {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

/-- A solution that approaches the free flight of `U f` is the packet with the amplitudes `f`, where `U` says
which free packet each packet approaches. -/
private lemma ae_eq_flight {Ψ : ℝ → Space3 → ℂ} (hΨ : L.IsFlight c Ψ) (hc : 0 < c) {T : Filter ℝ} [T.NeBot]
    (hT : ∀ p : ℝ → Prop, (∀ᶠ t in T, p t) → ∃ s, ∀ t ∈ Icc s (s + 1), p t) (U : SquareIntegrable →ₗᵢ[ℂ] SquareIntegrable)
    (hU : ∀ f, Tendsto (fun t => ‖flight hR hD hc t f - freeFlight c t (U f)‖) T (𝓝 0)) (f : SquareIntegrable)
    (h0 : Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖}, ‖Ψ t x - freeFlight c t (U f) x‖ ^ 2) T (𝓝 0)) (t : ℝ) :
    ∀ᵐ x : Space3, L.core < ‖x‖ → Ψ t x = flight hR hD hc t f x := by
  have ho := measurableSet_beyond L.core
  have hw := waveNorm_nonneg
  -- the hypothesis in terms of the norm beyond the core
  have h1 : Tendsto (fun t => ‖beyond L ((hΨ.memLp_wholeOf t).toLp _ - freeFlight c t (U f))‖) T (𝓝 0) := by
    have e : ∀ t, ‖beyond L ((hΨ.memLp_wholeOf t).toLp _ - freeFlight c t (U f))‖ =
        Real.sqrt (∫ x in {x : Space3 | L.core < ‖x‖}, ‖Ψ t x - freeFlight c t (U f) x‖ ^ 2) := fun t => by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_beyond_sq]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub ((hΨ.memLp_wholeOf t).toLp _) (freeFlight c t (U f))),
        ae_restrict_of_ae (hΨ.memLp_wholeOf t).coeFn_toLp, ae_restrict_mem ho] with x a b hx
      rw [a, Pi.sub_apply, b, wholeOf, indicator_of_mem hx]
    simp only [e]
    simpa using h0.sqrt
  have key := hΨ.ae_eq_of_approx hc.ne' (t := t) (G := flight hR hD hc t f) (Lp.stronglyMeasurable _).measurable fun ε hε => ?_
  · filter_upwards [key] with x hx hx'
    rw [← hx, wholeOf, indicator_of_mem (show x ∈ {x : Space3 | L.core < ‖x‖} from hx')]
  -- a packet close to `f`
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.sqrt ε / 3 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ2 : (3 * δ) ^ 2 = ε := by rw [hδ, mul_div_cancel₀ _ (by norm_num), Real.sq_sqrt hε.le]
  obtain ⟨g, ⟨φ, k₁, k₂, h, e⟩, hg⟩ := Metric.mem_closure_iff.1 (dense_packets f) (δ / (waveNorm + 1)) (by positivity)
  have e : g = h.memLp.toLp φ := Lp.ext (e.trans h.memLp.coeFn_toLp.symm)
  have hP := isFlight_packet hR hD h hc
  have hfg : waveNorm * ‖f - g‖ ≤ δ := by
    rw [dist_eq_norm] at hg
    calc waveNorm * ‖f - g‖ ≤ (waveNorm + 1) * (δ / (waveNorm + 1)) :=
          mul_le_mul (by linarith) hg.le (norm_nonneg _) (by positivity)
      _ = δ := by field_simp
  have eP : ∀ t, flight hR hD hc t g = (hP.memLp_wholeOf t).toLp _ := fun t => by
    rw [e, flight_toLp hR hD hc t h]; rfl
  refine ⟨L.packet φ c, hP, ?_, hT _ ?_⟩
  · have a1 : ∫⁻ x, ‖L.wholeOf (L.packet φ c) t x - flight hR hD hc t f x‖ₑ ^ 2 = ENNReal.ofReal (‖flight hR hD hc t (g - f)‖ ^ 2) := by
      rw [norm_sq_eq_integral, ← lintegral_sq_eq ((memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).1 (Lp.memLp _)), map_sub]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (flight hR hD hc t g) (flight hR hD hc t f), (hP.memLp_wholeOf t).coeFn_toLp] with x a b
      rw [a, Pi.sub_apply, eP, b]
    rw [a1, norm_flight, norm_sub_rev]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hδ2]
    exact pow_le_pow_left₀ (by positivity) (hfg.trans (by linarith)) 2
  · filter_upwards [h1.eventually_lt_const hδ0, (hU g).eventually_lt_const hδ0] with s a1 a2
    have e1 : ∫ x in {x : Space3 | L.core < ‖x‖}, ‖Ψ s x - L.packet φ c s x‖ ^ 2 =
        ‖beyond L ((hΨ.memLp_wholeOf s).toLp _ - flight hR hD hc s g)‖ ^ 2 := by
      rw [norm_beyond_sq]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub ((hΨ.memLp_wholeOf s).toLp _) (flight hR hD hc s g)),
        ae_restrict_of_ae (hΨ.memLp_wholeOf s).coeFn_toLp, ae_restrict_of_ae (hP.memLp_wholeOf s).coeFn_toLp,
        ae_restrict_mem ho] with x a b d hx
      rw [a, Pi.sub_apply, b, eP, d, wholeOf, wholeOf, indicator_of_mem hx, indicator_of_mem hx]
    have e2 : (hΨ.memLp_wholeOf s).toLp _ - flight hR hD hc s g =
        ((hΨ.memLp_wholeOf s).toLp _ - freeFlight c s (U f)) + freeFlight c s (U (f - g)) -
          (flight hR hD hc s g - freeFlight c s (U g)) := by rw [map_sub, map_sub]; abel
    have a3 : ‖beyond L ((hΨ.memLp_wholeOf s).toLp _ - flight hR hD hc s g)‖ ≤ 3 * δ := by
      rw [e2, map_sub, map_add]
      have b1 := norm_beyond_le (L := L) (freeFlight c s (U (f - g)))
      have b2 := norm_beyond_le (L := L) (flight hR hD hc s g - freeFlight c s (U g))
      rw [norm_freeFlight, LinearIsometry.norm_map] at b1
      refine (norm_sub_le _ _).trans ?_
      have b3 := norm_add_le (beyond L ((hΨ.memLp_wholeOf s).toLp _ - freeFlight c s (U f))) (beyond L (freeFlight c s (U (f - g))))
      linarith
    rw [e1, ← hδ2]
    exact pow_le_pow_left₀ (norm_nonneg _) a3 2

/-- **No other solution starts as the same free packet**, for every square-integrable amplitude `f`, a
Gaussian among them: a solution that approaches the free packet `f` long before the collision is the colliding
packet with the amplitudes `f` at every time. -/
theorem IsFlight.ae_eq_flight_of_start {Ψ : ℝ → Space3 → ℂ} (hΨ : L.IsFlight c Ψ) (hc : 0 < c) (f : SquareIntegrable)
    (h0 : Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖}, ‖Ψ t x - freeFlight c t f x‖ ^ 2) atBot (𝓝 0)) (t : ℝ) :
    ∀ᵐ x : Space3, L.core < ‖x‖ → Ψ t x = flight hR hD hc t f x :=
  ae_eq_flight hR hD hΨ hc (T := atBot) (fun p hp => by
    obtain ⟨N, hN⟩ := eventually_atBot.1 hp
    exact ⟨N - 1, fun t ht => hN t (by linarith [ht.2])⟩) LinearIsometry.id (tendsto_flight_before hR hD hc) f h0 t

/-- **No other solution ends as the same free packet**: a solution that approaches the free packet `f` long
after the collision is the colliding packet with the amplitudes that the scattering operator turns into `f`. -/
theorem IsFlight.ae_eq_flight_of_end {Ψ : ℝ → Space3 → ℂ} (hΨ : L.IsFlight c Ψ) (hc : 0 < c) (f : SquareIntegrable)
    (h0 : Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖}, ‖Ψ t x - freeFlight c t f x‖ ^ 2) atTop (𝓝 0)) (t : ℝ) :
    ∀ᵐ x : Space3, L.core < ‖x‖ → Ψ t x = flight hR hD hc t ((scatteringOperator hR hD).symm f) x :=
  ae_eq_flight hR hD hΨ hc (T := atTop) (fun p hp => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hp
    exact ⟨N, fun t ht => hN t ht.1⟩) (scatteringOperator hR hD).toLinearIsometry (tendsto_flight_after hR hD hc) _
    (by simpa using h0) t

end LongTail

end PhyslibColdAtoms.Scattering
