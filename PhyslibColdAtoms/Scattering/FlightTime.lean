/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PulseSlope
import Mathlib.Algebra.Order.Chebyshev

/-!
# The counts of a pair after a flight of a given time

## Overview

`AtomPlaces` proves that the counts of a pair after its mirror pulses and its splitting pulses settle to those of the model for long flights. This file bounds the error for a flight of a given time `t`. It has three parts:

* `d` : how far the wave of the pair still is from its final momenta when the mirror pulses begin,
* `offPath` : each path sees the beams at its own place only up to an error that falls with `t`,
* `overlap` : the paths that end at different places still interfere a little.

## Key results

* `Edge D T e f` : at most the part `e (1 + |η|)` of the atoms gets into the selection `D` or out of it when the momentum changes by `η/T`.
* `norm_overlap_le` : **what is left of the interference of two parts** that fly apart with the velocity `w`.
* `abs_countIn_parts_le` : parts at different places are counted one by one, up to this interference.
* `PairFlight.offPath_le` : a pair after both pulses, against the sum over its sixteen paths.
* `PairFlight.abs_count_sub_le` : **each count is within `countError` of the model.**

## Hypotheses

Those of `AtomPlaces`, beams that are sums of plane waves (`FlightNumbers.Bound`), a wave of the pair that is steady and has a mean square velocity, and few pairs near the edge of the selection (`FlightNumbers.Wave`). `d` is a
number here and not worked out.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

section Parts

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-! ## A. How fast parts at different places stop interfering -/

/-- The selected momenta as a function. -/
noncomputable def chosen (D : Set S) : S → ℂ := D.indicator fun _ => 1

/-- **How many atoms are near the edge of the selected momenta** `D`: those that a change of the momentum by `η/T` takes into `D` or out of it are at most `e` times `1 + |η|`. -/
def Edge (D : Set S) (T e : ℝ) (f : Packet S) : Prop := ∀ η : S, ∫ κ, ‖chosen D (κ + T⁻¹ • η) - chosen D κ‖ * ‖f κ‖ ^ 2 ≤ e * (1 + ‖η‖)

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
lemma norm_chosen_le (D : Set S) (κ : S) : ‖chosen D κ‖ ≤ 1 := by
  classical
  by_cases h : κ ∈ D <;> simp [chosen, h]

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
lemma tame_chosen {D : Set S} (mD : MeasurableSet D) : Tame (chosen D) := ⟨measurable_const.indicator mD, 1, norm_chosen_le D⟩

lemma integrable_mul_packets (f g : Packet S) : Integrable (fun κ => ‖f κ‖ * ‖g κ‖) ∧ ∫ κ, ‖f κ‖ * ‖g κ‖ ≤ ‖f‖ * ‖g‖ := by
  have i := (Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm
  refine ⟨i, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure S)) Real.HolderConjugate.two_two (f := fun κ => ‖f κ‖) (g := fun κ => ‖g κ‖) (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => norm_nonneg _) (by simpa using (Lp.memLp f).norm) (by simpa using (Lp.memLp g).norm)
  refine h.trans (le_of_eq ?_)
  have e : ∀ q : Packet S, (∫ κ, ‖q κ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖q‖ := fun q => by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg q), norm_sq_packet]
    simp
  rw [e, e]

/-- **What is left of the interference of two parts** that fly apart with the velocity `w`, among the atoms with momenta in `D`, after the time `t`. -/
theorem norm_overlap_le {D : Set S} (mD : MeasurableSet D) {w : S} (hw : w ≠ 0) (e : ℝ) {t : ℝ} (ht : 0 < t) {H H' : Packet S} {l l' d d' : ℝ} (hH : Steady t l H)
    (hH' : Steady t l' H') (dH : Edge D t d H) (dH' : Edge D t d' H') :
    ‖∫ κ, ph (t * (⟪κ, w⟫_ℝ + e)) * (chosen D κ * (conj (H κ) * H' κ))‖ ≤ (1 / 2) * ((l * ‖H'‖ + l' * ‖H‖ + (d + d') / 2) * (1 + Real.pi / ‖w‖)) := by
  have n0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨η, hη⟩ : ∃ η : S, η = (Real.pi / ‖w‖ ^ 2) • w := ⟨_, rfl⟩
  have nη : ‖η‖ = Real.pi / ‖w‖ := by rw [hη, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have ea : (Real.pi / (t * ‖w‖ ^ 2)) • w = t⁻¹ • η := by rw [hη, smul_smul]; congr 1; field_simp
  have tD := tame_chosen mD
  have iF : Integrable fun κ => chosen D κ * (conj (H κ) * H' κ) := by
    refine (integrable_mul_packets H H').1.mono' ?_ (ae_of_all _ fun κ => ?_)
    · exact tD.meas.aestronglyMeasurable.mul ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable H)).mul (Lp.aestronglyMeasurable H'))
    · rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_of_le_one_left (by positivity) (norm_chosen_le D κ)
  refine (norm_interference_le iF hw e ht).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [ea, ← nη]
  -- the three ways in which the product changes
  obtain ⟨i1, b1⟩ := integrable_mul_packets (shift (t⁻¹ • η) H - H) H'
  obtain ⟨i2, b2⟩ := integrable_mul_packets (shift (t⁻¹ • η) H) (shift (t⁻¹ • η) H' - H')
  obtain ⟨E, hE⟩ : ∃ E : S → ℝ, E = fun κ => ‖chosen D (κ + t⁻¹ • -η) - chosen D κ‖ * ((‖H (κ + t⁻¹ • -η)‖ ^ 2 + ‖H' (κ + t⁻¹ • -η)‖ ^ 2) / 2) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Packet S → S → ℝ, E' = fun q κ => ‖chosen D (κ + t⁻¹ • η) - chosen D κ‖ * ‖q κ‖ ^ 2 := ⟨_, rfl⟩
  have iE' : ∀ q, Integrable (E' q) := fun q => by
    rw [hE']
    refine (integrable_norm_sq_packet q).bdd_mul (c := 2) ?_ (ae_of_all _ fun κ => ?_)
    · exact ((tD.meas.comp (by fun_prop : Measurable fun κ : S => κ + t⁻¹ • η)).sub tD.meas).norm.aestronglyMeasurable
    · rw [norm_norm]; exact (norm_sub_le _ _).trans (by linarith [norm_chosen_le D (κ + t⁻¹ • η), norm_chosen_le D κ])
  have eE : ∀ κ, E κ = (fun κ => (E' H κ + E' H' κ) / 2) (κ - t⁻¹ • η) := fun κ => by
    simp only [hE, hE', smul_neg, ← sub_eq_add_neg, sub_add_cancel]
    rw [norm_sub_rev]; ring
  have iE : Integrable E := by
    rw [funext eE]
    exact (((iE' H).add (iE' H')).div_const 2).comp_sub_right (t⁻¹ • η)
  have bE : ∫ κ, E κ ≤ (d + d') / 2 * (1 + ‖η‖) := by
    rw [funext eE, integral_sub_right_eq_self (fun κ => (E' H κ + E' H' κ) / 2) (t⁻¹ • η), integral_div, integral_add (iE' H) (iE' H')]
    have a1 := dH η
    have a2 := dH' η
    rw [hE']
    linarith
  have k : ∫ κ, ‖chosen D κ * (conj (H κ) * H' κ) - chosen D (κ - t⁻¹ • η) * (conj (H (κ - t⁻¹ • η)) * H' (κ - t⁻¹ • η))‖ ≤
      ∫ κ, (‖(shift (t⁻¹ • η) H - H) κ‖ * ‖H' κ‖ + ‖shift (t⁻¹ • η) H κ‖ * ‖(shift (t⁻¹ • η) H' - H') κ‖ + E κ) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ((i1.add i2).add iE) ?_
    filter_upwards [coeFn_shift (t⁻¹ • η) H, coeFn_shift (t⁻¹ • η) H', Lp.coeFn_sub (shift (t⁻¹ • η) H) H, Lp.coeFn_sub (shift (t⁻¹ • η) H') H'] with κ h1 h2 h3 h4
    rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2, hE]
    simp only [smul_neg, ← sub_eq_add_neg]
    generalize κ - t⁻¹ • η = κ'
    have e1 : chosen D κ * (conj (H κ) * H' κ) - chosen D κ' * (conj (H κ') * H' κ') = -(chosen D κ * (conj (H κ' - H κ) * H' κ)) - chosen D κ * (conj (H κ') * (H' κ' - H' κ)) -
        (chosen D κ' - chosen D κ) * (conj (H κ') * H' κ') := by rw [map_sub]; ring
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_neg, norm_mul, norm_mul, RCLike.norm_conj]; exact mul_le_of_le_one_left (by positivity) (norm_chosen_le D κ)
    · rw [norm_mul, norm_mul, RCLike.norm_conj]; exact mul_le_of_le_one_left (by positivity) (norm_chosen_le D κ)
    · rw [norm_mul, norm_mul, RCLike.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      linarith [sq_nonneg (‖H κ'‖ - ‖H' κ'‖)]
  refine k.trans ((integral_add (i1.add i2) iE).trans_le ?_)
  rw [show (∫ κ, ((fun κ => ‖(shift (t⁻¹ • η) H - H) κ‖ * ‖H' κ‖) + fun κ => ‖shift (t⁻¹ • η) H κ‖ * ‖(shift (t⁻¹ • η) H' - H') κ‖) κ) = _ from integral_add i1 i2]
  have c1 := b1.trans (mul_le_mul_of_nonneg_right (hH η) (norm_nonneg _))
  have c2 := b2.trans (mul_le_mul_of_nonneg_left (hH' η) (norm_nonneg _))
  rw [norm_shift] at c2
  have : (l * ‖H'‖ + l' * ‖H‖ + (d + d') / 2) * (1 + ‖η‖) = l * (1 + ‖η‖) * ‖H'‖ + ‖H‖ * (l' * (1 + ‖η‖)) + (d + d') / 2 * (1 + ‖η‖) := by ring
  rw [this]
  linarith

/-- **Parts at different places are counted one by one**, up to an interference that falls with the time `t`. -/
theorem abs_countIn_parts_le {Λ : Type*} [Fintype Λ] {θ : Λ → S → ℝ} (mθ : ∀ l, Measurable (θ l)) {w₀ : ℝ} (h0 : 0 < w₀)
    (h : ∀ l l', l ≠ l' → ∃ w : S, w₀ ≤ ‖w‖ ∧ ∃ e : ℝ, ∀ κ, θ l κ - θ l' κ = ⟪κ, w⟫_ℝ + e) {H : Λ → Packet S} {D : Set S} (mD : MeasurableSet D) {t : ℝ} (ht : 0 < t)
    {c d N : Λ → ℝ} (hc : ∀ l, Steady t (c l) (H l)) (hd : ∀ l, Edge D t (d l) (H l)) (hN : ∀ l, ‖H l‖ ≤ N l) :
    |countIn D (∑ l, mult (fun κ => ph (-(t * θ l κ))) (H l)) - ∑ l, countIn D (H l)| ≤
      ((∑ l, c l) * (∑ l, N l) + Fintype.card Λ * (∑ l, d l) / 2) * (1 + Real.pi / w₀) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Packet S →L[ℂ] Packet S, P = mult (chosen D) := ⟨_, rfl⟩
  have tD := tame_chosen mD
  have cP : ∀ f, countIn D f = ‖P f‖ ^ 2 := fun f => by rw [hP]; exact countIn_eq mD f
  have tp : ∀ l, Tame fun κ => ph (-(t * θ l κ)) := fun l => tame_ph (θ := fun κ => -(t * θ l κ)) ((mθ l).const_mul _).neg
  have c0 := fun l => (hc l).nonneg
  have N0 := fun l => (norm_nonneg _).trans (hN l)
  have d0 : ∀ l, 0 ≤ d l := fun l => by
    have := (integral_nonneg fun κ => by positivity).trans (hd l 0)
    simpa using this
  obtain ⟨I, hI⟩ : ∃ I : Λ → Λ → ℂ, I = fun l l' => ⟪P (mult (fun κ => ph (-(t * θ l κ))) (H l)), P (mult (fun κ => ph (-(t * θ l' κ))) (H l'))⟫_ℂ := ⟨_, rfl⟩
  have e1 : ((countIn D (∑ l, mult (fun κ => ph (-(t * θ l κ))) (H l)) : ℝ) : ℂ) = ∑ l, ∑ l', I l l' := by
    rw [cP, map_sum, Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sum_inner]
    simp only [inner_sum, hI]
  have dia : ∀ l, I l l = ((countIn D (H l) : ℝ) : ℂ) := fun l => by
    rw [cP, hI]
    simp only
    have : P (mult (fun κ => ph (-(t * θ l κ))) (H l)) = mult (fun κ => ph (-(t * θ l κ))) (P (H l)) := by
      rw [hP, mult_mult tD (tp l), mult_mult (tp l) tD]; congr 2; funext κ; exact mul_comm _ _
    rw [inner_self_eq_norm_sq_to_K, this, norm_mult_ph (θ := fun κ => -(t * θ l κ)) ((mθ l).const_mul _).neg]
    norm_cast
  have off : ∀ l l', l ≠ l' → ‖I l l'‖ ≤ (1 / 2) * ((c l * N l' + c l' * N l + (d l + d l') / 2) * (1 + Real.pi / w₀)) := fun l l' hl => by
    obtain ⟨w, hw, e, he⟩ := h l l' hl
    have hw0 : w ≠ 0 := norm_pos_iff.1 (h0.trans_le hw)
    have k := norm_overlap_le mD hw0 e ht (hc l) (hc l') (hd l) (hd l')
    have eq : I l l' = ∫ κ, ph (t * (⟪κ, w⟫_ℝ + e)) * (chosen D κ * (conj (H l κ) * H l' κ)) := by
      rw [hI]
      simp only [hP]
      rw [mult_mult tD (tp l), mult_mult tD (tp l'), inner_mult_left (tD.mul (tp l)), mult_mult (tD.mul (tp l)).conj (tD.mul (tp l')), inner_mult ((tD.mul (tp l)).conj.mul (tD.mul (tp l')))]
      refine integral_congr_ae (ae_of_all _ fun κ => ?_)
      have q : conj (chosen D κ) * chosen D κ = chosen D κ := by by_cases h : κ ∈ D <;> simp [chosen, h]
      have q2 : ph (t * θ l κ) * ph (-(t * θ l' κ)) = ph (t * (⟪κ, w⟫_ℝ + e)) := by rw [← ph_add, ← he]; congr 1; ring
      simp only [map_mul, conj_ph, neg_neg]
      rw [← q2]
      linear_combination (ph (t * θ l κ) * ph (-(t * θ l' κ)) * (conj (H l κ) * H l' κ)) * q
    rw [eq]
    refine k.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have := hN l; have := hN l'; have := c0 l; have := c0 l'; have := d0 l; have := d0 l'; have := N0 l; have := N0 l'
    have := Real.pi_pos
    gcongr
  have e2 : (((countIn D (∑ l, mult (fun κ => ph (-(t * θ l κ))) (H l)) - ∑ l, countIn D (H l) : ℝ)) : ℂ) = ∑ l, ∑ l', if l = l' then 0 else I l l' := by
    rw [Complex.ofReal_sub, e1, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← dia, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), add_sub_cancel_left, ← Finset.add_sum_erase Finset.univ (fun l' => if l = l' then 0 else I l l') (Finset.mem_univ l)]
    simp only [ite_true, zero_add]
    exact Finset.sum_congr rfl fun l' hl' => (ite_eq_right (Finset.ne_of_mem_erase hl').symm).symm
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e2]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' _ =>
    (?_ : _ ≤ (1 / 2) * ((c l * N l' + c l' * N l + (d l + d l') / 2) * (1 + Real.pi / w₀))))).trans_eq ?_)
  · split_ifs with hl
    · have := c0 l; have := c0 l'; have := d0 l; have := d0 l'; have := N0 l; have := N0 l'
      have := Real.pi_pos
      rw [norm_zero]; positivity
    · exact off l l' hl
  · simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-! ### Sums of parts -/

lemma Steady.sum {γ : Type*} {T c : ℝ} {X : γ → Packet S} (s : Finset γ) (h : ∀ i ∈ s, Steady T c (X i)) : Steady T (s.card * c) (∑ i ∈ s, X i) := fun η => by
  classical
  have e : shift (T⁻¹ • η) (∑ i ∈ s, X i) = ∑ i ∈ s, shift (T⁻¹ • η) (X i) := by
    refine Lp.ext ?_
    have a1 := coeFn_shift_of_ae (T⁻¹ • η) (Lp.coeFn_finsetSum (s := s) (f := X))
    have a2 := (Finset.eventually_all s).2 fun i _ => coeFn_shift (T⁻¹ • η) (X i)
    filter_upwards [a1, Lp.coeFn_finsetSum (s := s) (f := fun i => shift (T⁻¹ • η) (X i)), a2] with x h1 h2 h3
    rw [h1, h2, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h3 i hi).symm
  rw [e, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi η).trans_eq (by rw [nsmul_eq_mul, mul_assoc]))

lemma integrable_edge {D : Set S} (mD : MeasurableSet D) (a : S) (q : Packet S) : Integrable fun κ => ‖chosen D (κ + a) - chosen D κ‖ * ‖q κ‖ ^ 2 := by
  have tD := tame_chosen mD
  refine (integrable_norm_sq_packet q).bdd_mul (c := 2) ?_ (ae_of_all _ fun κ => ?_)
  · exact ((tD.meas.comp (by fun_prop : Measurable fun κ : S => κ + a)).sub tD.meas).norm.aestronglyMeasurable
  · rw [norm_norm]; exact (norm_sub_le _ _).trans (by linarith [norm_chosen_le D (κ + a), norm_chosen_le D κ])

/-- A smaller packet has fewer atoms near the edge. -/
lemma Edge.mono {D : Set S} (mD : MeasurableSet D) {T e : ℝ} {f g : Packet S} (h : Edge D T e f) (hg : ∀ᵐ κ, ‖g κ‖ ≤ ‖f κ‖) : Edge D T e g := fun η =>
  (integral_mono_ae (integrable_edge mD _ g) (integrable_edge mD _ f) (hg.mono fun _ hκ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hκ 2) (norm_nonneg _))).trans (h η)

lemma Edge.sum {γ : Type*} {D : Set S} (mD : MeasurableSet D) {T e : ℝ} {X : γ → Packet S} (s : Finset γ) (h : ∀ i ∈ s, Edge D T e (X i)) :
    Edge D T ((s.card : ℝ) ^ 2 * e) (∑ i ∈ s, X i) := fun η => by
  have k : ∫ κ, ‖chosen D (κ + T⁻¹ • η) - chosen D κ‖ * ‖(∑ i ∈ s, X i : Packet S) κ‖ ^ 2 ≤ ∫ κ, s.card * ∑ i ∈ s, ‖chosen D (κ + T⁻¹ • η) - chosen D κ‖ * ‖X i κ‖ ^ 2 := by
    refine integral_mono_ae (integrable_edge mD _ _) ((integrable_finsetSum _ fun i _ => integrable_edge mD _ (X i)).const_mul _) ?_
    filter_upwards [Lp.coeFn_finsetSum (s := s) (f := X)] with κ hκ
    simp only [hκ, Finset.sum_apply]
    rw [← Finset.mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖X i κ‖))
  refine k.trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_edge mD _ (X i)]
  calc _ ≤ (s.card : ℝ) * (s.card • (e * (1 + ‖η‖))) := mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi η) (by positivity)
    _ = _ := by rw [nsmul_eq_mul]; ring

end Parts

/-! ## B. The counts after a flight of a given time -/

namespace FlightNumbers

variable (F : FlightNumbers)

/-- The slope of all pulses of a pair in the momentum. -/
def slope : ℝ := 2 * (F.σ + (F.ρ₁ - F.ρ₀)) * F.steep

/-- **How far a pair is from the sum over its paths** after the pulses, when it was within `d` of its final momenta at their start. `t` is the time from the collision to the mirror pulses,
and `lam` says how much the wave changes over a momentum `1/t`. -/
noncomputable def offPath (t lam d : ℝ) : ℝ := d + 16 * F.a * (F.σ + 4 * (F.ρ₁ - F.ρ₀)) * placeRate F.m F.n F.r F.N F.V F.τ F.slope t lam

/-- **How much the missed parts still interfere**, when `e` of the pairs are within a momentum of `1/t` of the edge of the selection. -/
noncomputable def overlap (t lam e : ℝ) : ℝ := (256 * (lam + F.slope * F.N / t) * F.N + 162 * e) * (1 + Real.pi / F.w)

/-- **How far each count of pairs is from the model.** -/
noncomputable def countError (t lam e d : ℝ) : ℝ := F.offPath t lam d * (4 * F.N + 3 * F.offPath t lam d) + F.overlap t lam e

/-- **What the numbers say of the wave** `f` of a pair at the time `t`. -/
structure Wave (A₁ A₂ : FlyingAtom) (D : Set (Both Space3 Space3)) (t lam e : ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : Prop where
  size : ∀ i, ‖f i‖ ≤ F.N
  steady : ∀ i, Steady t lam (f i)
  spread : ∀ i k, Spread (pairVelocity A₁ A₂ k) F.V (f i)
  edge : ∀ i, Edge D t e (f i)

end FlightNumbers

lemma FlyingAtom.regular {A : FlyingAtom} {F : FlightNumbers} (b : F.Bound A) (φ : ℝ) : A.mirrorLaser.Regular F.a F.m ∧ (A.splitLaser φ).Regular F.a F.m :=
  ⟨⟨A.continuous_energy, fun _ _ => Complex.continuous_ofReal.comp A.continuous_mirrorProfile, fun i k s => (Finset.single_le_sum (f := fun k => ‖A.mirrorLaser.strength i k s‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans ((FlyingAtom.mirror_rated b).row i s), fun _ _ v => b.mirror_waves.bounds.1 v⟩,
    ⟨A.continuous_energy, fun _ _ => Complex.continuous_ofReal.comp A.continuous_splitProfile, fun i k s => (Finset.single_le_sum (f := fun k => ‖(A.splitLaser φ).strength i k s‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans ((FlyingAtom.split_rated b φ).row i s), fun _ _ v => b.split_waves.bounds.1 v⟩⟩

section Count

variable {A₁ A₂ : FlyingAtom} {F : FlightNumbers} (b₁ : F.Bound A₁) (b₂ : F.Bound A₂) (o : F.Ordered)
include b₁ b₂ o

omit b₂ in
lemma FlightNumbers.Bound.signs : 0 ≤ F.a ∧ 0 ≤ F.m ∧ 0 ≤ F.n ∧ 0 ≤ F.r ∧ 0 ≤ F.σ ∧ 0 ≤ F.steep ∧ 0 ≤ F.slope := by
  have a0 : 0 ≤ F.a := by linarith [(A₁.mirror.nonneg 0).trans (b₁.mirror_le 0)]
  have m0 : 0 ≤ F.m := (norm_nonneg _).trans (b₁.mirror_waves.bounds.1 0)
  have n0 : 0 ≤ F.n := by
    obtain ⟨μ, G, -, -, -, -, h1, h2, -⟩ := b₁.mirror_waves
    exact (integral_nonneg fun η => by positivity).trans h2
  have r0 : 0 ≤ F.r := A₁.c_pos.le.trans b₁.c_le
  have q0 : 0 ≤ F.q := (norm_nonneg _).trans b₁.kick_le
  have σ0 : 0 ≤ F.σ := A₁.mirror.duration_nonneg.trans b₁.mirror_end
  have τ0 : 0 ≤ F.τ := σ0.trans o.σ_le
  have st : 0 ≤ F.steep := by rw [FlightNumbers.steep]; positivity
  have ρ0 : 0 ≤ F.ρ₁ - F.ρ₀ := sub_nonneg.2 o.ρ_le
  exact ⟨a0, m0, n0, r0, σ0, st, by rw [FlightNumbers.slope]; positivity⟩

/-- **A pair after both pulses**, against the sum over its paths. -/
theorem PairFlight.offPath_le {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : F.τ ≤ t) {D : Set (Both Space3 Space3)} {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hf : F.Wave A₁ A₂ D t lam e f) {y z : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ y z)
    (start : sizeOf₂ (y 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d) :
    sizeOf₂ (z F.ρ₁ - fun i => ∑ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), mult (fun κ => ph (-(t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ))))
      (pathPart (fun j => pairMirrorTurn A₁ A₂ j F.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f i c)) ≤ F.offPath t lam d := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have rg := fun (A : FlyingAtom) (b : F.Bound A) => FlyingAtom.regular b
  have k := two_pulses_le (L := pairMirror A₁ A₂) (L' := pairSplit A₁ A₂ φ₁ φ₂) a0 (pairLasers_regular a0 (rg A₁ b₁ φ₁).1 (rg A₂ b₂ φ₂).1) (pairLasers_regular a0 (rg A₁ b₁ φ₁).2 (rg A₂ b₂ φ₂).2)
    (pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)) (pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _))
    (pairLasers_rated (FlyingAtom.mirror_rated b₁) (FlyingAtom.mirror_rated b₂)) (pairLasers_rated (FlyingAtom.split_rated b₁ φ₁) (FlyingAtom.split_rated b₂ φ₂)) ht hτ σ0
    (fun s hs => by rw [abs_of_nonneg hs.1]; exact hs.2.trans o.σ_le) (fun s hs => by rw [abs_of_nonneg (o.ρ₀_nonneg.trans hs.1)]; exact hs.2.trans o.ρ₁_le)
    (fun c => pairMirror_turns c 0 F.σ) pairMirrorTurn_start (fun c => pairSplit_turns φ₁ φ₂ c F.ρ₀ F.ρ₁) (pairSplitTurn_start b₁.split_start b₂.split_start)
    (fun c => (FlyingAtom.mirror_sloped b₁ o c.1).pair (FlyingAtom.mirror_sloped b₂ o c.2)) (fun c => (FlyingAtom.split_sloped b₁ o φ₁ _).pair (FlyingAtom.split_sloped b₂ o φ₂ _))
    hf.size hf.steady hf.spread h.mirror start h.split h.flight (right_mem_Icc.2 o.ρ_le)
  refine k.trans (le_of_eq ?_)
  have e1 : F.σ * F.steep + F.σ * F.steep + ((F.ρ₁ - F.ρ₀) * F.steep + (F.ρ₁ - F.ρ₀) * F.steep) = F.slope := by rw [FlightNumbers.slope]; ring
  have e2 : Real.sqrt (Fintype.card (Fin 2 × Fin 2)) = 2 := by
    rw [show ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [e1, e2, FlightNumbers.offPath, show ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) = 4 by norm_num]
  ring

/-- One path of a pair is as steady as the wave, but for the slopes of the pulses. -/
lemma FlightNumbers.Wave.path {t lam e : ℝ} (ht : 0 < t) {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hf : F.Wave A₁ A₂ D t lam e f) (φ₁ φ₂ : ℝ) (i : Fin 2 × Fin 2) (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    ‖pathPart (fun j => pairMirrorTurn A₁ A₂ j F.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f i c‖ ≤ F.N ∧
      Steady t (lam + F.slope * F.N / t) (pathPart (fun j => pairMirrorTurn A₁ A₂ j F.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f i c) ∧
      Edge D t e (pathPart (fun j => pairMirrorTurn A₁ A₂ j F.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f i c) := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have m1 : F.σ ∈ Icc 0 F.σ := right_mem_Icc.2 σ0
  have m2 : F.ρ₁ ∈ Icc F.ρ₀ F.ρ₁ := right_mem_Icc.2 o.ρ_le
  have g1 : Sloped (pairMirrorTurn A₁ A₂ c.1) 0 F.σ (F.σ * F.steep + F.σ * F.steep) := (FlyingAtom.mirror_sloped b₁ o c.1.1).pair (FlyingAtom.mirror_sloped b₂ o c.1.2)
  have g2 : Sloped (pairSplitTurn A₁ A₂ φ₁ φ₂ c) F.ρ₀ F.ρ₁ ((F.ρ₁ - F.ρ₀) * F.steep + (F.ρ₁ - F.ρ₀) * F.steep) := (FlyingAtom.split_sloped b₁ o φ₁ _).pair (FlyingAtom.split_sloped b₂ o φ₂ _)
  have t1 := (pairMirror_turns (A₁ := A₁) (A₂ := A₂) c.1 0 F.σ).tame m1 c.2 c.1
  have t2 := (pairSplit_turns (A₁ := A₁) (A₂ := A₂) φ₁ φ₂ c F.ρ₀ F.ρ₁).tame m2 i c.2
  have l1 := fun κ => g1.le_one _ m1 κ c.2 c.1
  have l2 := fun κ => g2.le_one _ m2 κ i c.2
  have n1 : ‖mult (fun κ => pairMirrorTurn A₁ A₂ c.1 F.σ κ c.2 c.1) (f c.1)‖ ≤ F.N := ((norm_mult_le t1.meas l1 _).trans_eq (one_mul _)).trans (hf.size _)
  refine ⟨((norm_mult_le t2.meas l2 _).trans_eq (one_mul _)).trans n1, ?_, (hf.edge c.1).mono mD ?_⟩
  · refine (((hf.steady c.1).mult ht g1.nonneg t1.meas l1 fun κ κ' => g1.slope _ m1 κ κ' _ _).mult ht g2.nonneg t2.meas l2 fun κ κ' => g2.slope _ m2 κ κ' _ _).mono ?_
    have h1 : (F.σ * F.steep + F.σ * F.steep) * ‖f c.1‖ / t ≤ (F.σ * F.steep + F.σ * F.steep) * F.N / t := by have := hf.size c.1; have := g1.nonneg; gcongr
    have h2 : ((F.ρ₁ - F.ρ₀) * F.steep + (F.ρ₁ - F.ρ₀) * F.steep) * ‖mult (fun κ => pairMirrorTurn A₁ A₂ c.1 F.σ κ c.2 c.1) (f c.1)‖ / t ≤
        ((F.ρ₁ - F.ρ₀) * F.steep + (F.ρ₁ - F.ρ₀) * F.steep) * F.N / t := by have := g2.nonneg; gcongr
    have h3 : F.slope * F.N / t = (F.σ * F.steep + F.σ * F.steep) * F.N / t + ((F.ρ₁ - F.ρ₀) * F.steep + (F.ρ₁ - F.ρ₀) * F.steep) * F.N / t := by rw [FlightNumbers.slope]; ring
    linarith
  · filter_upwards [coeFn_mult t2 (mult (fun κ => pairMirrorTurn A₁ A₂ c.1 F.σ κ c.2 c.1) (f c.1)), coeFn_mult t1 (f c.1)] with κ h1 h2
    rw [pathPart, h1, h2, norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (l2 κ)).trans (mul_le_of_le_one_left (norm_nonneg _) (l1 κ))

omit b₁ b₂ o in
/-- How many of the sixteen paths of a pair end at each of the nine places. -/
lemma card_places : (∑ l : Fin 3 × Fin 3, ((Finset.univ.filter fun c => pairMeet c = l).card : ℝ) = 16) ∧ ∑ l : Fin 3 × Fin 3, ((Finset.univ.filter fun c => pairMeet c = l).card : ℝ) ^ 2 = 36 := by
  have h1 : ∑ l : Fin 3 × Fin 3, (Finset.univ.filter fun c => pairMeet c = l).card = 16 := by decide
  have h2 : ∑ l : Fin 3 × Fin 3, (Finset.univ.filter fun c => pairMeet c = l).card ^ 2 = 36 := by decide
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The pulses don't make atoms. -/
lemma PairFlight.norm_end_le {t d φ₁ φ₂ : ℝ} (N0 : 0 ≤ F.N) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ‖f i‖ ≤ F.N) {y z : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ y z) (start : sizeOf₂ (y 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d) (i : Fin 2 × Fin 2) :
    ‖z F.ρ₁ i‖ ≤ 2 * F.N + d := by
  obtain ⟨a0, -, -, -, σ0, -, -⟩ := FlightNumbers.Bound.signs b₁ o
  have R1 := pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).1 (FlyingAtom.regular b₂ φ₂).1
  have h1 := h.split.sizeOf₂_le (pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).2 (FlyingAtom.regular b₂ φ₂).2)
    (pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)) (right_mem_Icc.2 o.ρ_le)
  have h2 := h.mirror.sizeOf₂_le R1 (pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)) (right_mem_Icc.2 σ0)
  have mE : ∀ n, Measurable fun κ => -(t * (pairMirror A₁ A₂).energy n κ) := fun n => ((R1.energy n).measurable.const_mul t).neg
  have h3 : sizeOf₂ (z F.ρ₀) = sizeOf₂ (y F.σ) := by
    simp only [sizeOf₂]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [h.flight n, norm_mult_ph (mE n)]
  have h4 : sizeOf₂ (fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ 2 * F.N := by
    refine (sizeOf₂_le_of_forall N0 fun i => ?_).trans_eq ?_
    · rw [norm_mult_ph (mE i)]; exact hf i
    · rw [show ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5 := sizeOf₂_add_le (y 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) (fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i))
  rw [sub_add_cancel] at h5
  linarith [norm_le_sizeOf₂ (z F.ρ₁) i]

/-- **The sixteen paths of a pair, counted place by place.** -/
lemma FlightNumbers.Wave.abs_overlap_le {t lam e : ℝ} (ht : 0 < t) {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hf : F.Wave A₁ A₂ D t lam e f) (φ₁ φ₂ : ℝ) (i j : Fin 2) (θ : ℝ) :
    |countIn D (∑ l, mult (fun κ => ph (-(t * placePhase A₁ A₂ l κ))) (∑ c with pairMeet c = l, pathPart (fun j => pairMirrorTurn A₁ A₂ j F.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f (i, j) c)) -
      ∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) θ i j κ| ≤ F.overlap t lam e := by
  have σ0 : 0 ≤ F.σ := A₁.mirror.duration_nonneg.trans b₁.mirror_end
  have pX := fun c => hf.path b₁ b₂ o ht mD φ₁ φ₂ (i, j) c
  rw [← sum_countIn_places φ₁ φ₂ σ0 o.ρ_le b₁.mirror_end b₂.mirror_end b₁.split_end b₂.split_end f mD i j θ]
  have s2 := abs_countIn_parts_le (θ := placePhase A₁ A₂) (t := t) measurable_placePhase o.w_pos (places_apart b₁.part b₂.part) mD ht
    (c := fun l => (Finset.univ.filter fun c => pairMeet c = l).card * (lam + F.slope * F.N / t))
    (d := fun l => ((Finset.univ.filter fun c => pairMeet c = l).card : ℝ) ^ 2 * e) (N := fun l => (Finset.univ.filter fun c => pairMeet c = l).card * F.N)
    (fun l => Steady.sum _ fun c _ => (pX c).2.1) (fun l => Edge.sum mD _ fun c _ => (pX c).2.2)
    (fun l => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun c _ => (pX c).1).trans_eq (by rw [nsmul_eq_mul])))
  obtain ⟨q1, q2⟩ := card_places
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, q1, q2] at s2
  refine s2.trans_eq ?_
  rw [FlightNumbers.overlap, show ((Fintype.card (Fin 3 × Fin 3) : ℕ) : ℝ) = 9 by norm_num]
  ring

/-- **How far the counts are from those of the model** after a flight of the time `t`. `d` is how far the wave is from its final momenta when the mirror pulses begin. -/
theorem PairFlight.abs_count_sub_le {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : F.τ ≤ t) {D : Set (Both Space3 Space3)} (mD : MeasurableSet D)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : F.Wave A₁ A₂ D t lam e f) {y z : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ y z) (start : sizeOf₂ (y 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d) (i j : Fin 2) (θ : ℝ) :
    |countIn D (z F.ρ₁ (i, j)) - ∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) θ i j κ| ≤ F.countError t lam e d := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have N0 : 0 ≤ F.N := (norm_nonneg _).trans (hf.size 0)
  have V0 := (hf.spread 0 0).nonneg
  have l0 := (hf.steady 0).nonneg
  have τ0 : 0 ≤ F.τ := σ0.trans o.σ_le
  have d0 : 0 ≤ d := (sizeOf₂_nonneg _).trans start
  have ρ0 : 0 ≤ F.ρ₁ - F.ρ₀ := sub_nonneg.2 o.ρ_le
  have near := (norm_le_sizeOf₂ _ (i, j)).trans (h.offPath_le b₁ b₂ o ht hτ hf start)
  rw [Pi.sub_apply, sum_paths_eq t (pathPart (fun j => pairMirrorTurn A₁ A₂ j F.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f (i, j))] at near
  have s2 := hf.abs_overlap_le b₁ b₂ o ht mD φ₁ φ₂ i j θ
  have nz := h.norm_end_le b₁ b₂ o N0 hf.size start (i, j)
  have dδ : d ≤ F.offPath t lam d := by
    rw [FlightNumbers.offPath, placeRate]
    exact le_add_of_nonneg_right (by positivity)
  rw [FlightNumbers.countError]
  generalize F.offPath t lam d = δ at near dδ ⊢
  generalize (∑ l, mult (fun κ => ph (-(t * placePhase A₁ A₂ l κ))) (∑ c with pairMeet c = l, pathPart (fun j => pairMirrorTurn A₁ A₂ j F.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f (i, j) c)) = G
    at near s2
  have nG : ‖G‖ ≤ 2 * F.N + d + δ := by
    have := norm_sub_norm_le G (z F.ρ₁ (i, j))
    rw [norm_sub_rev] at this
    linarith
  have s1 : |countIn D (z F.ρ₁ (i, j)) - countIn D G| ≤ δ * (4 * F.N + 3 * δ) :=
    (abs_countIn_sub_le mD _ _).trans (mul_le_mul near (by linarith) (by positivity) (d0.trans dδ))
  exact (abs_sub_le _ (countIn D G) _).trans (add_le_add s1 s2)

end Count

end PhyslibColdAtoms.Scattering
