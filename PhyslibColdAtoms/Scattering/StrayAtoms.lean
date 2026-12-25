/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderBeam

/-!
# How many atoms a gentle pulse sends to the wrong rungs

## Overview

A step to a wrong rung is detuned by the energy that the atom would gain, so its push turns fast, and a slow pulse does little there. An integration by parts makes this a bound: the amplitude
that goes astray falls like one over the detuning.

## Key results

* `norm_integral_fast_le` : a push that turns fast does little.
* `Gentle` : a pulse with a bounded strength and a bounded slope. It may start and end with a jump.
* `norm_stray_le` : **the stray amplitude is at most `B(m + d(m'/2 + m²B/4))/ν`** for a pulse of the duration `d`, the largest strength `m` and the largest slope `m'`, a beam with the largest
  relative strength `B`, and a wrong step that is detuned by `ν`.
* `stray_eq_zero` : one pulse reaches only the rungs `-1` and `2`.

## Hypotheses

The strength of the pulse has a bounded derivative between its two ends.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate Interval

/-! ## A. A fast phase -/

/-- **A push that turns fast does little.** The push is `p e^{iνr} w` with a slow strength `p` and a slow amplitude `w`. -/
theorem norm_integral_fast_le {p p' : ℝ → ℝ} {w w' : ℝ → ℂ} {ν m m' D α β : ℝ} (hν : 0 < |ν|) (hαβ : α ≤ β) (dp : ∀ r, HasDerivAt p (p' r) r) (cw : Continuous w)
    (dw : ∀ r ∈ Ico α β, HasDerivWithinAt w (w' r) (Ici r) r) (hp : ∀ r ∈ Icc α β, |p r| ≤ m) (hp' : ∀ r ∈ Icc α β, |p' r| ≤ m') (hw : ∀ r ∈ Icc α β, ‖w r‖ ≤ 1)
    (hw' : ∀ r ∈ Ico α β, ‖w' r‖ ≤ D) : ‖∫ r in α..β, (p r : ℂ) * (ph (r * ν) * w r)‖ ≤ (2 * m + (β - α) * (m' + m * D)) / |ν| := by
  have cp : Continuous p := continuous_iff_continuousAt.2 fun r => (dp r).continuousAt
  have cph : Continuous ph := by unfold ph; fun_prop
  have hν0 : (ν : ℂ) ≠ 0 := by simpa using hν
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun r => (p r : ℂ) * (ph (r * ν) * w r) := ⟨_, rfl⟩
  have cf : Continuous f := by rw [hf]; exact (Complex.continuous_ofReal.comp cp).mul ((cph.comp (by fun_prop)).mul cw)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun r => f r / (Complex.I * ν) := ⟨_, rfl⟩
  have nF : ∀ r ∈ Icc α β, ‖F r‖ ≤ m / |ν| := fun r hr => by
    rw [hF, hf]
    simp only [norm_div, norm_mul, norm_ph, one_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right ?_ hν.le
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw r hr)).trans (hp r hr)
  have dph : ∀ r, HasDerivAt (fun r : ℝ => ph (r * ν)) (ph (r * ν) * (Complex.I * ν)) r := fun r => by
    have := (((hasDerivAt_id r).mul_const ν).ofReal_comp.mul_const Complex.I).cexp
    refine this.congr_deriv ?_
    simp only [ph, id, one_mul]; ring
  have dG : ∀ r ∈ Ico α β, HasDerivWithinAt (fun r => F r - ∫ x in α..r, f x) (((p' r : ℂ) * w r + p r * w' r) * ph (r * ν) / (Complex.I * ν)) (Ici r) r := fun r hr => by
    have h1 := (((dp r).ofReal_comp.hasDerivWithinAt (s := Ici r)).mul ((dph r).hasDerivWithinAt.mul (dw r hr))).div_const (Complex.I * ν)
    have h2 := (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable α r) cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).hasDerivWithinAt (s := Ici r)
    rw [hF, hf]
    rw [hf] at h2
    refine (h1.sub h2).congr_deriv ?_
    have : Complex.I * (ν : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hν0
    simp only [Pi.mul_apply]
    rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]
    ring
  have cG : ContinuousOn (fun r => F r - ∫ x in α..r, f x) (Icc α β) := by
    refine Continuous.continuousOn (Continuous.sub ?_ (intervalIntegral.continuous_primitive (fun a b => cf.intervalIntegrable a b) α))
    rw [hF]; exact cf.div_const _
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment cG dG (C := (m' + m * D) / |ν|) (fun r hr => by
    have hr' := Ico_subset_Icc_self hr
    rw [norm_div, norm_mul, norm_ph, mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) hν.le
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hw r hr')).trans (hp' r hr'))
      (mul_le_mul (hp r hr') (hw' r hr) (norm_nonneg _) ((abs_nonneg _).trans (hp r hr')))) β (right_mem_Icc.2 hαβ)
  simp only [intervalIntegral.integral_same, sub_zero] at key
  have e : ∫ r in α..β, (p r : ℂ) * (ph (r * ν) * w r) = F β - F α - (F β - (∫ x in α..β, f x) - F α) := by rw [hf]; ring
  rw [e]
  have a1 := nF β (right_mem_Icc.2 hαβ)
  have a2 := nF α (left_mem_Icc.2 hαβ)
  calc _ ≤ ‖F β - F α‖ + ‖F β - (∫ x in α..β, f x) - F α‖ := norm_sub_le _ _
    _ ≤ (m / |ν| + m / |ν|) + (m' + m * D) / |ν| * (β - α) := add_le_add ((norm_sub_le _ _).trans (add_le_add a1 a2)) key
    _ = _ := by ring

lemma integral_congr_between {f f' : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (h : ∀ r ∈ Ioo x y, f r = f' r) : ∫ r in x..y, f r = ∫ r in x..y, f' r := by
  rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-! ## B. Gentle pulses -/

/-- **A gentle pulse**: its Rabi frequency is at most `m`, and changes at most at the rate `m'`. -/
structure Gentle (P : PulseShape) (m m' : ℝ) : Prop where
  deriv : ∃ p' : ℝ → ℝ, (∀ t, HasDerivAt P.strength (p' t) t) ∧ ∀ t ∈ Icc 0 P.duration, |p' t| ≤ m'
  le : ∀ t ∈ Icc 0 P.duration, P.strength t ≤ m

/-- The bound for the amplitude of the atoms that a gentle pulse sends astray. `B` is the largest strength of the beam, and `ν` the smallest detuning of a wrong step. -/
noncomputable def spill (P : PulseShape) (B ν m m' : ℝ) : ℝ := B * (m + P.duration * (m' / 2 + m ^ 2 * B / 4)) / ν

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] {ρ : Type*} [Fintype ρ]

section Stray

variable {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PulseShape} {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {u : S → S}

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ρ] in
/-- No atom goes further than one step beyond the two states, as long as the lasers are quiet. -/
lemma stray_eq_zero {q : ρ} (h2 : rung q ≠ 2) (h1 : rung q ≠ -1) (h01 : rung q ≠ 0 ∧ rung q ≠ 1) (σ₀ σ₁ : ℝ) (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) (s : ℝ) (κ : S) :
    (ladder energy rung P s₀ g φ).stray u σ₀ σ₁ W q b s κ = 0 := by
  obtain ⟨h3, h4⟩ := h01
  have e : ∀ a : Fin 2, hop φ (rungs rung (.inr q)) (rungs rung (.inl a)) = 0 := fun a => by
    have e0 : rungs rung (.inl 0) = 0 := rfl
    have e1 : rungs rung (.inl 1) = 1 := rfl
    have e2 : rungs rung (.inr q) = rung q := rfl
    fin_cases a
    · exact hop_eq_zero (by change _ ≠ rungs rung (.inl 0) + 1; omega) (by change rungs rung (.inl 0) ≠ _; omega)
    · exact hop_eq_zero (by change _ ≠ rungs rung (.inl 1) + 1; omega) (by change rungs rung (.inl 1) ≠ _; omega)
  simp [Lasers.stray, Lasers.strayRate, ladder, e]

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype ρ] in
/-- **A gentle pulse sends few atoms astray.** `ν` is the detuning of the first wrong step, for this momentum. -/
theorem norm_stray_le {m m' : ℝ} (hP : Gentle P m m') (cE : ∀ i, Continuous (energy i)) (cg : Continuous g) (g0 : ∀ v, 0 ≤ g v) {B : ℝ} (hB : ∀ v, g v ≤ B)
    (cu : Continuous u) {σ₀ σ₁ : ℝ} (h0 : σ₀ ≤ s₀) (h1 : s₀ + P.duration ≤ σ₁) {ν : ℝ} (hν : 0 < ν) {q : ρ} {κ : S}
    (gap : ∀ a : Fin 2, hop φ (rungs rung (.inr q)) (rungs rung (.inl a)) ≠ 0 → ν ≤ |energy (.inr q) κ - energy (.inl a) κ|) (b : Fin 2) {s : ℝ} (hs : s ∈ Icc σ₀ σ₁) :
    ‖(ladder energy rung P s₀ g φ).stray u σ₀ σ₁ (beamMatrix (fun a => energy (.inl a)) P s₀ g0 φ u) q b s κ‖ ≤ spill P B ν m m' := by
  obtain ⟨⟨p', dp, hp'⟩, hm⟩ := hP
  have d0 := P.duration_nonneg
  have B0 : 0 ≤ B := (g0 0).trans (hB 0)
  have m0 : 0 ≤ m := (P.nonneg 0).trans (hm 0 ⟨le_rfl, d0⟩)
  have m0' : 0 ≤ m' := (abs_nonneg _).trans (hp' 0 ⟨le_rfl, d0⟩)
  have σ01 : σ₀ ≤ σ₁ := by linarith
  have X0 : 0 ≤ spill P B ν m m' := by unfold spill; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = beamMatrix (fun a => energy (.inl a)) P s₀ g0 φ u := ⟨_, rfl⟩
  have T : (beam (fun a => energy (.inl a)) P s₀ g φ).Turns u σ₀ σ₁ W := by rw [hW]; exact beam_turns (fun a => cE _) cg g0 cu σ₀ σ₁
  have nW : ∀ r κ i j, ‖W r κ i j‖ ≤ 1 := fun r κ i j => by
    rw [hW, beamMatrix, Matrix.of_apply, norm_mul, norm_mul, norm_ph, norm_ph, one_mul, mul_one]
    exact entry_norm_bound_of_unitary ((P.scale (g0 (u κ))).matrix_mem_unitaryGroup _ φ (pulseTime_mem P s₀ r)) i j
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun r => max σ₀ (min r σ₁) := ⟨_, rfl⟩
  have cc : Continuous c := by rw [hc]; fun_prop
  have mc : ∀ r, c r ∈ Icc σ₀ σ₁ := fun r => by rw [hc]; exact ⟨le_max_left _ _, max_le σ01 (min_le_right _ _)⟩
  have ec : ∀ r ∈ Icc σ₀ σ₁, c r = r := fun r hr => by simp only [hc]; rw [min_eq_left hr.2, max_eq_right hr.1]
  have cW : ∀ a, Continuous fun r => W (c r) κ a b := fun a => continuousOn_univ.1 ((T.cont κ a b).comp cc.continuousOn fun r _ => mc r)
  have cph : Continuous ph := by unfold ph; fun_prop
  -- one of the two states
  obtain ⟨I, hI⟩ : ∃ I : Fin 2 → ℝ → ℂ, I = fun a r => ((if r ∈ Ico s₀ (s₀ + P.duration) then P.strength (r - s₀) / 2 else 0 : ℝ) : ℂ) *
      (ph (r * (energy (.inr q) κ - energy (.inl a) κ)) * W (c r) κ a b) := ⟨_, rfl⟩
  have iI : ∀ a x y, IntervalIntegrable (I a) volume x y := fun a x y => by
    rw [hI]
    have m1 : Measurable fun r : ℝ => ((if r ∈ Ico s₀ (s₀ + P.duration) then P.strength (r - s₀) / 2 else 0 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (Measurable.ite measurableSet_Ico ((P.cont.comp (by fun_prop : Continuous fun s => s - s₀)).div_const 2).measurable measurable_const)
    refine (intervalIntegrable_const (c := m / 2)).mono_fun' (m1.mul ((cph.comp (by fun_prop)).mul (cW a)).measurable).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    simp only [norm_mul, norm_ph, one_mul, Complex.norm_real]
    refine (mul_le_of_le_one_right (norm_nonneg _) (nW _ _ _ _)).trans ?_
    split_ifs with hr
    · rw [Real.norm_of_nonneg (div_nonneg (P.nonneg _) two_pos.le)]
      linarith [hm (r - s₀) ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    · simpa using by linarith
  have off : ∀ a r, r ∉ Ico s₀ (s₀ + P.duration) → I a r = 0 := fun a r hr => by rw [hI]; simp only [ite_eq_right hr, Complex.ofReal_zero, zero_mul]
  have one : ∀ a, hop φ (rungs rung (.inr q)) (rungs rung (.inl a)) ≠ 0 → ‖∫ r in σ₀..s, I a r‖ ≤ (m + P.duration * (m' / 2 + m ^ 2 * B / 4)) / ν := fun a ha => by
    have hg := gap a ha
    have Y0 : 0 ≤ (m + P.duration * (m' / 2 + m ^ 2 * B / 4)) / ν := by positivity
    rcases lt_or_ge s s₀ with h | h
    · have z : ∀ r ∈ Ioo σ₀ s, I a r = 0 := fun r hr => off a r fun h' => by linarith [h'.1, hr.2]
      rw [integral_congr_between (f' := fun _ => 0) hs.1 z]
      simpa using Y0
    · obtain ⟨e, he⟩ : ∃ e, e = min s (s₀ + P.duration) := ⟨_, rfl⟩
      have e1 : s₀ ≤ e := by rw [he]; exact le_min h (by linarith)
      have e2 : e ≤ s := by rw [he]; exact min_le_left _ _
      have e3 : e ≤ s₀ + P.duration := by rw [he]; exact min_le_right _ _
      have z1 : ∫ r in σ₀..s₀, I a r = 0 := by
        have z : ∀ r ∈ Ioo σ₀ s₀, I a r = 0 := fun r hr => off a r fun h' => by linarith [h'.1, hr.2]
        rw [integral_congr_between (f' := fun _ => 0) h0 z]
        simp
      have z2 : ∫ r in e..s, I a r = 0 := by
        have z : ∀ r ∈ Ioo e s, I a r = 0 := fun r hr => off a r fun h' => by
          rcases min_choice s (s₀ + P.duration) with h3 | h3 <;> rw [h3] at he
          · linarith [hr.1, hr.2]
          · linarith [h'.2, hr.1]
        rw [integral_congr_between (f' := fun _ => 0) e2 z]
        simp
      rw [← intervalIntegral.integral_add_adjacent_intervals (iI a σ₀ s₀) (iI a s₀ s), ← intervalIntegral.integral_add_adjacent_intervals (iI a s₀ e) (iI a e s), z1, z2, zero_add, add_zero]
      have z3 : ∀ r ∈ Ioo s₀ e, I a r = ((P.strength (r - s₀) / 2 : ℝ) : ℂ) * (ph (r * (energy (.inr q) κ - energy (.inl a) κ)) * W (c r) κ a b) := fun r hr => by
        have : r ∈ Ico s₀ (s₀ + P.duration) := ⟨hr.1.le, hr.2.trans_le e3⟩
        rw [hI]; simp only [ite_eq_left this]
      rw [integral_congr_between e1 z3]
      have k := norm_integral_fast_le (p := fun r => P.strength (r - s₀) / 2) (p' := fun r => p' (r - s₀) / 2) (w := fun r => W (c r) κ a b)
        (w' := fun r => -Complex.I * ∑ k, (beam (fun a => energy (.inl a)) P s₀ g φ).strength a k r * ((beam (fun a => energy (.inl a)) P s₀ g φ).profile a k (u κ) *
          ph (r * ((beam (fun a => energy (.inl a)) P s₀ g φ).energy a κ - (beam (fun a => energy (.inl a)) P s₀ g φ).energy k κ))) * W r κ k b)
        (ν := energy (.inr q) κ - energy (.inl a) κ) (m := m / 2) (m' := m' / 2) (D := m / 2 * B) (α := s₀) (β := e) (hν.trans_le hg) e1
        (fun r => by
          have := ((dp (r - s₀)).comp r ((hasDerivAt_id r).sub_const s₀)).div_const 2
          simpa using this) (cW a) (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) (fun r _ => nW _ _ _ _) (fun r hr => ?_)
      · refine k.trans ?_
        have : (2 * (m / 2) + (e - s₀) * (m' / 2 + m / 2 * (m / 2 * B))) ≤ m + P.duration * (m' / 2 + m ^ 2 * B / 4) := by
          have : (e - s₀) * (m' / 2 + m / 2 * (m / 2 * B)) ≤ P.duration * (m' / 2 + m / 2 * (m / 2 * B)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
        exact div_le_div₀ (by positivity) this hν hg
      · have hr' : r ∈ Ico σ₀ σ₁ := ⟨h0.trans hr.1, by linarith [hr.2]⟩
        refine (T.deriv r hr' κ a b).congr_of_eventuallyEq ?_ (by rw [ec r (Ico_subset_Icc_self hr')])
        filter_upwards [Ico_mem_nhdsGE hr'.2] with x hx
        rw [ec x ⟨hr'.1.trans hx.1, hx.2.le⟩]
      · rw [abs_of_nonneg (div_nonneg (P.nonneg _) two_pos.le)]
        linarith [hm (r - s₀) ⟨by linarith [hr.1], by linarith [hr.2]⟩]
      · rw [abs_div, abs_two]
        linarith [hp' (r - s₀) ⟨by linarith [hr.1], by linarith [hr.2]⟩]
      · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        have only : ∀ k, k = a → (beam (fun a => energy (.inl a)) P s₀ g φ).strength a k r = 0 := fun k hk => by
          subst hk
          fin_cases k <;> simp [beam]
        have t1 : ∀ k, ‖(beam (fun a => energy (.inl a)) P s₀ g φ).strength a k r‖ ≤ if k = a then 0 else m / 2 := fun k => by
          split_ifs with hk
          · rw [only k hk, norm_zero]
          · have h1 : ‖(!![0, ph (-φ); ph φ, 0] : Matrix (Fin 2) (Fin 2) ℂ) a k‖ ≤ 1 := by fin_cases a <;> fin_cases k <;> simp [norm_ph]
            rw [beam, norm_mul]
            refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ?_
            rw [Complex.norm_real, ite_eq_left ⟨hr.1, hr.2.trans_le e3⟩, Real.norm_of_nonneg (div_nonneg (P.nonneg _) two_pos.le)]
            linarith [hm (r - s₀) ⟨by linarith [hr.1], by linarith [hr.2]⟩]
        have t2 : ∀ k, ‖(beam (fun a => energy (.inl a)) P s₀ g φ).profile a k (u κ)‖ ≤ B := fun k => by
          change ‖((g (u κ) : ℝ) : ℂ)‖ ≤ B
          rw [Complex.norm_real, Real.norm_of_nonneg (g0 _)]; exact hB _
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun k => (if k = a then 0 else m / 2) * B) fun k _ => ?_).trans_eq (by fin_cases a <;> simp [Fin.sum_univ_two]))
        rw [norm_mul, norm_mul, norm_mul, norm_ph, mul_one]
        have p1 : 0 ≤ (if k = a then 0 else m / 2 : ℝ) := by positivity
        exact (mul_le_of_le_one_right (by positivity) (nW _ _ _ _)).trans (mul_le_mul (t1 k) (t2 k) (norm_nonneg _) p1)
  -- both states
  have eS : (ladder energy rung P s₀ g φ).stray u σ₀ σ₁ W q b s κ = -Complex.I * ∑ a, hop φ (rungs rung (.inr q)) (rungs rung (.inl a)) * g (u κ) * ∫ r in σ₀..s, I a r := by
    rw [Lasers.stray]
    congr 1
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun a _ => (iI a σ₀ s).const_mul _]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Lasers.strayRate, ladder, hI, hc]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [← hW, eS, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have each : ∀ a, ‖hop φ (rungs rung (.inr q)) (rungs rung (.inl a)) * g (u κ) * ∫ r in σ₀..s, I a r‖ ≤ if hop φ (rungs rung (.inr q)) (rungs rung (.inl a)) = 0 then 0 else spill P B ν m m' := fun a => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (g0 _)]
    split_ifs with ha
    · rw [ha, norm_zero, zero_mul, zero_mul]
    · rw [spill, mul_div_assoc]
      refine mul_le_mul ?_ (one a ha) (norm_nonneg _) B0
      exact (mul_le_of_le_one_left (g0 _) (norm_hop_le _ _ _)).trans (hB _)
  -- a wrong rung is next to only one of the two states
  have single : hop φ (rungs rung (.inr q)) (rungs rung (.inl 0)) = 0 ∨ hop φ (rungs rung (.inr q)) (rungs rung (.inl 1)) = 0 := by
    have e0 : rungs rung (.inl 0) = 0 := rfl
    have e1 : rungs rung (.inl 1) = 1 := rfl
    by_cases h : rungs rung (.inr q) = 1 ∨ rungs rung (.inr q) = -1
    · right; rw [e1]; exact hop_eq_zero (by omega) (by omega)
    · left; rw [e0]; exact hop_eq_zero (by omega) (by omega)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => each a).trans ?_)
  rw [Fin.sum_univ_two]
  rcases single with h | h
  · rw [ite_eq_left h, zero_add]; split_ifs <;> first | exact X0 | exact le_rfl
  · rw [ite_eq_left h, add_zero]; split_ifs <;> first | exact X0 | exact le_rfl

end Stray

end PhyslibColdAtoms.Scattering
