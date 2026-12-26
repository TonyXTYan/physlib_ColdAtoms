/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.Floor
import PhyslibColdAtoms.Scattering.LightBeams

/-!
# A pulse of light on an atom at a known place

## Overview

Two light beams act on an atom with an excited state and any number of momentum states. The atom is at a known place in the beams. The pulse then acts almost as an ideal pulse on two states. This file bounds how far it is off, for any
pulse shape.

## Key results

* `LightFields.lightShift` : the phase that the light shift gives to all momentum states.
* `InLight.near` : **the pulse of light is an ideal pulse** with a light shift, up to the part `lightOff` of the amplitude. This also holds when the excited states go on to other states at a rate `β`, for instance by the emission of a photon. The
  rate `β` counts like a spread of the detuning, and so drops out for a large detuning.

## Hypotheses

Those of `LightBeams`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology ComplexConjugate InnerProductSpace

/-! ## A. The numbers -/

/-- The amplitude that a pulse of light sends to one of the two next rungs. `w` bounds the coupling to the excited state, `w'` its slope in time, `D` is the detuning, `R` the detuning of a wrong step and `T` the duration. -/
noncomputable def lightSpill (w w' D R T : ℝ) : ℝ := (w ^ 2 / (2 * D) + T * (w * w' / (2 * D) + w ^ 2 / (4 * D) * (w ^ 2 / D))) / R

/-- **How far a pulse of light is from an ideal pulse**, as a part of the amplitude. `ν` bounds the change of the detuning with the motion of the atom. -/
noncomputable def lightOff (w w' D ν R T : ℝ) : ℝ :=
  2 * (w / D * (1 + 2 * lightSpill w w' D R T)) + T * (w ^ 2 / D * (2 * lightSpill w w' D R T) + ((w' + ν * w) * (1 + 2 * lightSpill w w' D R T) + w * (w ^ 2 / D)) / D) + 2 * lightSpill w w' D R T

/-- **The phase of the light shift** `(Ω₁² + Ω₂²)/4D` for an atom where the fields have the relative strength `√g`. -/
noncomputable def LightFields.lightShift (F : LightFields) (s₀ s g : ℝ) : ℝ := (F.w₁ ^ 2 + F.w₂ ^ 2) / (4 * F.D) * g * ∫ x in s₀..s, F.shape (x - s₀) ^ 2

lemma LightFields.hasDerivAt_lightShift (F : LightFields) (s₀ s g : ℝ) : HasDerivAt (fun s => F.lightShift s₀ s g) ((F.w₁ ^ 2 + F.w₂ ^ 2) / (4 * F.D) * g * F.shape (s - s₀) ^ 2) s := by
  have c : Continuous fun x => F.shape (x - s₀) ^ 2 := (F.continuous_shape.comp (by fun_prop)).pow 2
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_mul _

/-! ## B. Outside the pulse -/

section Still

variable {S : Type*} [NormedAddCommGroup S] [MeasurableSpace S] {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Lasers ι S} {u : S → S} {σ₀ σ₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}

omit [NormedAddCommGroup S] in
/-- While the lasers are off nothing happens. -/
lemma Lasers.Turns.still (h : L.Turns u σ₀ σ₁ W) {a b : ℝ} (ha : σ₀ ≤ a) (hab : a ≤ b) (hb : b ≤ σ₁) (off : ∀ s ∈ Ico a b, ∀ i j, L.strength i j s = 0) (κ : S) : W b κ = W a κ := by
  ext i j
  refine constant_of_has_deriv_right_zero (f := fun s => W s κ i j) ((h.cont κ i j).mono (Icc_subset_Icc ha hb)) (fun s hs => ?_) b (right_mem_Icc.2 hab)
  have d := h.deriv s ⟨ha.trans hs.1, hs.2.trans_le hb⟩ κ i j
  simpa [off s hs] using d

omit [NormedAddCommGroup S] in
/-- **Amplitudes that the lasers leave alone.** The amplitudes `v` don't change under the lasers. Then an atom that is near them stays near them. -/
lemma Lasers.Turns.stay_near (h : L.Turns u σ₀ σ₁ W) (hH : L.Hermitian) {a b : ℝ} (ha : σ₀ ≤ a) (hab : a ≤ b) (hb : b ≤ σ₁) {κ : S} (i : ι) {v : EuclideanSpace ℂ ι} (rest : ∀ s ∈ Ico a b, L.turnRate u s κ v = 0) :
    ‖Lasers.amplitudes W κ i b - v‖ ≤ ‖Lasers.amplitudes W κ i a - v‖ := by
  have sub : ∀ (s : ℝ) (x y : EuclideanSpace ℂ ι), L.turnRate u s κ (x - y) = L.turnRate u s κ x - L.turnRate u s κ y := fun s x y => by
    ext j; simp [Lasers.turnRate, mul_sub, Finset.sum_sub_distrib]
  have k := norm_le_of_turn_add (f := fun s => Lasers.amplitudes W κ i s - v) (p := fun s => L.turnRate u s κ (Lasers.amplitudes W κ i s - v)) (e := fun _ => 0) (c := 0) hab
    (((h.continuousOn_amplitudes κ i).mono (Icc_subset_Icc ha hb)).sub continuousOn_const) le_rfl
    (fun s hs => by rw [add_zero, sub, rest s hs, sub_zero]; exact (h.hasDeriv_amplitudes κ i ⟨ha.trans hs.1, hs.2.trans_le hb⟩).sub_const v) (fun s _ => Lasers.re_inner_turnRate hH u s κ _) fun _ _ => by simp
  rwa [mul_zero, add_zero] at k

end Still

/-- Functions that are switched on and off are measurable. -/
lemma Lasers.Switched.measurable {f : ℝ → ℂ} (h : Lasers.Switched f) : Measurable f := by
  have c : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) x => f ((⌊(n + 1 : ℝ) * x⌋ + 1) / (n + 1))) (fun n => ?_) (tendsto_pi_nhds.2 fun x => ?_)
  · exact (measurable_from_top (f := fun k : ℤ => f ((k + 1) / (n + 1)))).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  · have up : ∀ n : ℕ, x ≤ (⌊(n + 1 : ℝ) * x⌋ + 1) / (n + 1) ∧ ((⌊(n + 1 : ℝ) * x⌋ + 1) / (n + 1) : ℝ) ≤ x + 1 / (n + 1) := fun n => by
      have n0 : (0 : ℝ) < n + 1 := by positivity
      constructor
      · rw [le_div_iff₀ n0]; linarith [Int.lt_floor_add_one ((n + 1 : ℝ) * x)]
      · rw [div_le_iff₀ n0, show (x + 1 / (n + 1)) * (n + 1 : ℝ) = (n + 1) * x + 1 by field_simp]; linarith [Int.floor_le ((n + 1 : ℝ) * x)]
    have t : Tendsto (fun n : ℕ => ((⌊(n + 1 : ℝ) * x⌋ + 1) / (n + 1) : ℝ)) atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using c.const_add x) (fun n => (up n).1) fun n => (up n).2
    exact (h.right x).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, Eventually.of_forall fun n => (up n).1⟩)

/-! ## C. The guess -/

section Pulse

variable {ρ ε : Type*} [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} (F : LightFields) (φ₁ φ₂ : ℝ)

/-- The coupling at the time `s`, where the fields have the relative strength `q`. -/
noncomputable def LightFields.coupleAt (r : ρ → ℤ) (m : ε → Option ℤ) (s₀ q s : ℝ) (k i : Fin 2 ⊕ (ρ ⊕ ε)) : ℂ := F.couple φ₁ φ₂ r m k i * ((F.shape (s - s₀) / 2 * q : ℝ) : ℂ)

/-- Its slope in time. -/
noncomputable def LightFields.coupleSlope (r : ρ → ℤ) (m : ε → Option ℤ) (s₀ q s : ℝ) (k i : Fin 2 ⊕ (ρ ⊕ ε)) : ℂ := F.couple φ₁ φ₂ r m k i * ((F.slope (s - s₀) / 2 * q : ℝ) : ℂ)

variable {F φ₁ φ₂}

omit [Fintype ρ] [Fintype ε] in
lemma hasDerivAt_coupleAt (s₀ q s : ℝ) (k i : Fin 2 ⊕ (ρ ⊕ ε)) : HasDerivAt (fun s => F.coupleAt φ₁ φ₂ r m s₀ q s k i) (F.coupleSlope φ₁ φ₂ r m s₀ q s k i) s := by
  have h := ((((F.deriv (s - s₀)).comp s ((hasDerivAt_id s).sub_const s₀)).div_const 2).mul_const q).ofReal_comp.const_mul (F.couple φ₁ φ₂ r m k i)
  refine h.congr_deriv ?_
  simp [LightFields.coupleSlope]

/-- The couplings are small when the fields are. -/
lemma band_couple (R : Rungs r m) {x w : ℝ} (hx : (F.w₁ + F.w₂) / 2 * |x| ≤ w) : (∀ k, ∑ i, ‖F.couple φ₁ φ₂ r m k i * ((x / 2 : ℝ) : ℂ)‖ ≤ w) ∧ ∀ i, ∑ k, ‖F.couple φ₁ φ₂ r m k i * ((x / 2 : ℝ) : ℂ)‖ ≤ w := by
  have e : ‖((x / 2 : ℝ) : ℂ)‖ = |x| / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  have b := sum_couple_le F φ₁ φ₂ R
  have x0 : 0 ≤ |x| / 2 := by positivity
  refine ⟨fun k => ?_, fun i => ?_⟩ <;> simp only [norm_mul, e, ← Finset.sum_mul]
  · linarith [mul_le_mul_of_nonneg_right (b.1 k) x0]
  · linarith [mul_le_mul_of_nonneg_right (b.2 i) x0]

variable (F φ₁ φ₂) in
/-- The amplitudes `a` of an ideal pulse on the two states, with the phase of the light shift. -/
noncomputable def shifted (s₀ q : ℝ) (a : ℝ → Fin 2 → ℂ) (s : ℝ) : Fin 2 ⊕ (ρ ⊕ ε) → ℂ := Sum.elim (fun i => ph (-F.lightShift s₀ s (q ^ 2)) * a s i) 0

omit [Fintype ρ] [Fintype ε] in
lemma shifted_inr (s₀ q : ℝ) (a : ℝ → Fin 2 → ℂ) (s : ℝ) (x : ρ ⊕ ε) : shifted F s₀ q a s (.inr x) = 0 := rfl

/-- **What the light does to the two states**: one step on the ladder with half the Rabi frequency `Ω = Ω₁Ω₂/2|D|`, and the light shift. -/
lemma twoSteps_shifted (R : Rungs r m) (En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ) (s₀ q : ℝ) (a : ℝ → Fin 2 → ℂ) (s : ℝ) {i : Fin 2 ⊕ (ρ ⊕ ε)} {n : ℤ} (hi : nearRung r i = some n) :
    twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (shifted F s₀ q a s) i = -Complex.I * ∑ b : Fin 2,
      (hop (φ₁ - φ₂) n (![0, 1] b) * (F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2 : ℝ) + if n = ![0, 1] b then (((F.w₁ ^ 2 + F.w₂ ^ 2) / (4 * F.D) * q ^ 2 * F.shape (s - s₀) ^ 2 : ℝ) : ℂ) else 0) *
        ph (s * (En i - En (.inl b))) * (ph (-F.lightShift s₀ s (q ^ 2)) * a s b) := by
  have D0 : (F.D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 F.D_ne
  rw [twoSteps_eq, Fintype.sum_sum_type]
  simp only [shifted_inr, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have k : ∑ j, conj (F.coupleAt φ₁ φ₂ r m s₀ q s j i) * F.coupleAt φ₁ φ₂ r m s₀ q s j (.inl b) =
      (((F.shape (s - s₀) / 2 * q) ^ 2 : ℝ) : ℂ) * (F.w₁ * F.w₂ * F.sgn * hop (φ₁ - φ₂) n (![0, 1] b) + if n = ![0, 1] b then (F.w₁ ^ 2 + F.w₂ ^ 2 : ℂ) else 0) := by
    rw [← sum_couple_two F φ₁ φ₂ R hi b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LightFields.coupleAt, map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [k, shifted, Sum.elim_inl]
  congr 2
  have e : (F.sgn : ℂ) = F.D * ((|F.D| : ℝ) : ℂ)⁻¹ := by rw [LightFields.sgn]; push_cast; rw [div_eq_mul_inv]
  rw [e]
  split_ifs <;> (push_cast; field_simp; ring)

/-- The excited states get nothing in two steps. -/
lemma twoSteps_far (En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ) (s₀ q s : ℝ) (y : Fin 2 ⊕ (ρ ⊕ ε) → ℂ) {i : Fin 2 ⊕ (ρ ⊕ ε)} (hi : nearRung r i = none) :
    twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s y i = 0 := by
  have z : ∀ j, F.coupleAt φ₁ φ₂ r m s₀ q s j i = 0 := fun j => by
    have : F.couple φ₁ φ₂ r m j i = 0 := by
      by_contra h
      obtain ⟨-, -, b, hb⟩ := couple_ne_zero F φ₁ φ₂ h
      rw [hi] at hb; exact absurd hb (by simp)
    rw [LightFields.coupleAt, this, zero_mul]
  simp [twoSteps, z]

/-- **The amplitudes of an ideal pulse with the light shift** follow the light, as long as the other rungs are left out. -/
lemma hasDeriv_shifted (R : Rungs r m) (En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ) {s₀ q s : ℝ} {a : ℝ → Fin 2 → ℂ}
    (da : ∀ i : Fin 2, HasDerivWithinAt (fun s => a s i) (-Complex.I * ∑ k : Fin 2, hop (φ₁ - φ₂) (![0, 1] i) (![0, 1] k) * (F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2 : ℝ) *
      ph (s * (En (.inl i) - En (.inl k))) * a s k) (Ici s) s) (i : Fin 2) :
    HasDerivWithinAt (fun s => shifted F s₀ q a s (.inl i : Fin 2 ⊕ (ρ ⊕ ε))) (twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (shifted F s₀ q a s) (.inl i)) (Ici s) s := by
  have dp := ((F.hasDerivAt_lightShift s₀ s (q ^ 2)).neg.ofReal_comp.mul_const Complex.I).cexp
  have h := (dp.hasDerivWithinAt (s := Ici s)).mul (da i)
  refine h.congr_deriv ?_
  rw [twoSteps_shifted R En s₀ q a s (n := ![0, 1] i) rfl]
  have d : ∀ b : Fin 2, (![0, 1] i = (![0, 1] b : ℤ)) ↔ i = b := fun b => by fin_cases i <;> fin_cases b <;> simp
  simp only [d, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, mul_zero, ph_zero]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ph, Pi.neg_apply]; ring
  · simp only [ph, Pi.neg_apply]; push_cast; ring

/-! ## D. The atoms that go to the next rungs -/

omit [Fintype ρ] [Fintype ε] in
lemma continuous_coupleAt (s₀ q : ℝ) (k i : Fin 2 ⊕ (ρ ⊕ ε)) : Continuous fun s => F.coupleAt φ₁ φ₂ r m s₀ q s k i := by
  have := F.continuous_shape
  unfold LightFields.coupleAt; fun_prop

omit [Fintype ρ] [Fintype ε] in
lemma continuous_shifted {s₀ q : ℝ} {a : ℝ → Fin 2 → ℂ} (ca : ∀ i, Continuous fun s => a s i) (i : Fin 2 ⊕ (ρ ⊕ ε)) : Continuous fun s => shifted F s₀ q a s i := by
  rcases i with i | x
  · have c : Continuous fun s => F.lightShift s₀ s (q ^ 2) := continuous_iff_continuousAt.2 fun s => (F.hasDerivAt_lightShift s₀ s _).continuousAt
    have cp : Continuous ph := by unfold ph; fun_prop
    exact (cp.comp c.neg).mul (ca i)
  · exact continuous_const

lemma continuous_twoSteps_shifted (En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ) {s₀ q : ℝ} {a : ℝ → Fin 2 → ℂ} (ca : ∀ i, Continuous fun s => a s i) (i : Fin 2 ⊕ (ρ ⊕ ε)) :
    Continuous fun s => twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (shifted F s₀ q a s) i := by
  have cp : Continuous ph := by unfold ph; fun_prop
  have cc := fun k i => continuous_coupleAt (F := F) (φ₁ := φ₁) (φ₂ := φ₂) (r := r) (m := m) s₀ q k i
  have cs := fun i => continuous_shifted (F := F) (s₀ := s₀) (q := q) (ρ := ρ) (ε := ε) ca i
  have p : ∀ k i, Continuous fun s : ℝ => ph (s * (En k - En i)) := fun k i => cp.comp (by fun_prop)
  unfold twoSteps follow
  refine continuous_const.mul (continuous_finsetSum _ fun j _ => ((Complex.continuous_conj.comp (cc j i)).mul (p i j)).mul (continuous_const.mul (continuous_finsetSum _ fun l _ => ((cc j l).mul (p j l)).mul (cs l))))

variable (F φ₁ φ₂) in
/-- The amplitudes on the other rungs. -/
noncomputable def beyond (r : ρ → ℤ) (m : ε → Option ℤ) (En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ) (s₀ q : ℝ) (a : ℝ → Fin 2 → ℂ) (s : ℝ) : Fin 2 ⊕ (ρ ⊕ ε) → ℂ :=
  Sum.elim 0 (Sum.elim (fun j => ∫ x in s₀..s, twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q x) x (shifted F s₀ q a x) (.inr (.inl j))) 0)

/-- What an ideal pulse with the light shift would do in the light of the two beams: the two states, and what goes to the others. -/
lemma hasDeriv_guess (R : Rungs r m) (En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ) {s₀ q s : ℝ} {a : ℝ → Fin 2 → ℂ} (ca : ∀ i, Continuous fun s => a s i)
    (da : ∀ i : Fin 2, HasDerivWithinAt (fun s => a s i) (-Complex.I * ∑ k : Fin 2, hop (φ₁ - φ₂) (![0, 1] i) (![0, 1] k) * (F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2 : ℝ) *
      ph (s * (En (.inl i) - En (.inl k))) * a s k) (Ici s) s) :
    HasDerivWithinAt (fun s => shifted F s₀ q a s + beyond F φ₁ φ₂ r m En s₀ q a s) (twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (shifted F s₀ q a s)) (Ici s) s := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  rcases i with i | j | e
  · simpa [beyond] using hasDeriv_shifted R En da i
  · have c := continuous_twoSteps_shifted (F := F) (φ₁ := φ₁) (φ₂ := φ₂) (r := r) (m := m) En (s₀ := s₀) (q := q) ca (.inr (.inl j))
    have h := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable s₀ s) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).hasDerivWithinAt (s := Ici s)
    simpa [beyond, shifted] using h
  · rw [twoSteps_far En s₀ q s _ (show nearRung r (.inr (.inr e) : Fin 2 ⊕ (ρ ⊕ ε)) = none from rfl)]
    simpa [beyond, shifted] using hasDerivWithinAt_const s (Ici s) (0 : ℂ)

/-- Couplings between the states in `ε` don't see the others. -/
lemma norm_through_onFar (K : ε → ε → ℂ) (x : Fin 2 ⊕ (ρ ⊕ ε) → ℂ) : ‖vec (through (onFar K) x)‖ = ‖vec (through K fun e => x (.inr (.inr e)))‖ := by
  rw [norm_vec, norm_vec, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [through, onFar]

/-- **The excited states go on to others at most at the rate `b`.** `K` are the couplings of all states in `ε` with each other, and `m` tells which of them are the excited states that the beams reach. -/
def PassOn (m : ε → Option ℤ) (K : ε → ε → ℂ) (b : ℝ) : Prop := ∀ x : ε → ℂ, (∀ e, m e = none → x e = 0) → ‖vec (through K x)‖ ≤ b * ‖vec x‖

variable (F φ₁ φ₂) in
/-- **An atom at one place in the light**, with one momentum: what the bounds need. `a` are the amplitudes of an ideal pulse with this strength, and `q` the relative strength of the fields. `K` are the other couplings of the excited states. -/
structure InLight (r : ρ → ℤ) (m : ε → Option ℤ) (En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ) (K : ℝ → ε → ε → ℂ) (s₀ T q w w' ν β G : ℝ) (a : ℝ → Fin 2 → ℂ) : Prop where
  rungs : Rungs r m
  q_nonneg : 0 ≤ q
  T_nonneg : 0 ≤ T
  cont : ∀ i, Continuous fun s => a s i
  ideal : ∀ s ∈ Ico s₀ (s₀ + T), ∀ i : Fin 2, HasDerivWithinAt (fun s => a s i) (-Complex.I * ∑ k : Fin 2, hop (φ₁ - φ₂) (![0, 1] i) (![0, 1] k) * (F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2 : ℝ) *
      ph (s * (En (.inl i) - En (.inl k))) * a s k) (Ici s) s
  size : ∀ s ∈ Icc s₀ (s₀ + T), ‖vec (a s)‖ ≤ 1
  field : ∀ s ∈ Icc 0 T, (F.w₁ + F.w₂) / 2 * |F.shape s| * q ≤ w
  slope : ∀ s ∈ Icc 0 T, (F.w₁ + F.w₂) / 2 * |F.slope s| * q ≤ w'
  gap_pos : 0 < G
  gap : ∀ j (b : Fin 2), (r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1) → G ≤ |En (.inr (.inl j)) - En (.inl b)|
  ν_nonneg : 0 ≤ ν
  drift : ∀ e k i n, m e = some k → nearRung r i = some n → -1 ≤ n → n ≤ 2 → (n = k ∨ n = k + 1) → |En (.inr (.inr e)) - En i + F.D| ≤ ν
  β_nonneg : 0 ≤ β
  symm : ∀ s e e', conj (K s e e') = K s e' e
  passOn : ∀ s ∈ Ico s₀ (s₀ + T), PassOn m (K s) β

namespace InLight

variable {En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ} {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ} (h : InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a)
include h

omit [Fintype ρ] in
lemma w_nonneg : 0 ≤ w := le_trans (mul_nonneg (mul_nonneg (by linarith [F.w₁_nonneg, F.w₂_nonneg]) (abs_nonneg _)) h.q_nonneg) (h.field 0 ⟨le_rfl, h.T_nonneg⟩)

omit [Fintype ρ] in
lemma w'_nonneg : 0 ≤ w' := le_trans (mul_nonneg (mul_nonneg (by linarith [F.w₁_nonneg, F.w₂_nonneg]) (abs_nonneg _)) h.q_nonneg) (h.slope 0 ⟨le_rfl, h.T_nonneg⟩)

omit [Fintype ρ] in
lemma spill_nonneg : 0 ≤ lightSpill w w' |F.D| G T := by
  have := h.w_nonneg; have := h.w'_nonneg; have := abs_pos.2 F.D_ne; have := h.gap_pos; have := h.T_nonneg
  unfold lightSpill; positivity

omit [Fintype ρ] [Fintype ε] h in
lemma coupleAt_eq (s : ℝ) : F.coupleAt φ₁ φ₂ r m s₀ q s = fun k i => F.couple φ₁ φ₂ r m k i * (((F.shape (s - s₀) * q) / 2 : ℝ) : ℂ) := by
  funext k i; rw [LightFields.coupleAt]; congr 2; ring

omit [Fintype ρ] [Fintype ε] h in
lemma coupleSlope_eq (s : ℝ) : F.coupleSlope φ₁ φ₂ r m s₀ q s = fun k i => F.couple φ₁ φ₂ r m k i * (((F.slope (s - s₀) * q) / 2 : ℝ) : ℂ) := by
  funext k i; rw [LightFields.coupleSlope]; congr 2; ring

lemma band {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + T)) : Band (F.coupleAt φ₁ φ₂ r m s₀ q s) w ∧ Band (fun i k => conj (F.coupleAt φ₁ φ₂ r m s₀ q s k i)) w := by
  have b := band_couple (F := F) (φ₁ := φ₁) (φ₂ := φ₂) h.rungs (x := F.shape (s - s₀) * q) (w := w) (by
    rw [abs_mul, abs_of_nonneg h.q_nonneg, ← mul_assoc]; exact h.field _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  rw [coupleAt_eq]
  exact ⟨band_of_sums h.w_nonneg b.1 b.2, band_flip h.w_nonneg b.1 b.2⟩

lemma band_slope {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + T)) : Band (F.coupleSlope φ₁ φ₂ r m s₀ q s) w' := by
  have b := band_couple (F := F) (φ₁ := φ₁) (φ₂ := φ₂) h.rungs (x := F.slope (s - s₀) * q) (w := w') (by
    rw [abs_mul, abs_of_nonneg h.q_nonneg, ← mul_assoc]; exact h.slope _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  rw [coupleSlope_eq]
  exact band_of_sums h.w'_nonneg b.1 b.2

omit [Fintype ρ] in
lemma norm_shifted_apply_le {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + T)) (b : Fin 2) : ‖shifted (ρ := ρ) (ε := ε) F s₀ q a s (.inl b)‖ ≤ 1 := by
  rw [shifted, Sum.elim_inl, norm_mul, norm_ph, one_mul]
  exact (PiLp.norm_apply_le (vec (a s)) b).trans (h.size s hs)

lemma norm_shifted_le {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + T)) : ‖vec (shifted (ρ := ρ) (ε := ε) F s₀ q a s)‖ ≤ 1 := by
  refine le_trans (le_of_eq ?_) (h.size s hs)
  rw [norm_vec, norm_vec, Fintype.sum_sum_type]
  simp [shifted, norm_ph]

lemma norm_twoSteps_shifted_le {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + T)) : ‖vec (twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (shifted F s₀ q a s))‖ ≤ w ^ 2 / |F.D| := by
  have b := h.band hs
  have := abs_pos.2 F.D_ne
  refine (norm_twoSteps_le h.w_nonneg En b.1 b.2 s _).trans (mul_le_of_le_one_right (by positivity) (h.norm_shifted_le hs))

omit [Fintype ρ] in
/-- The strength of the pulse and its slope. -/
lemma strength_le {x : ℝ} (hx : x ∈ Icc s₀ (s₀ + T)) : |F.w₁ * F.w₂ * F.shape (x - s₀) ^ 2 / (4 * |F.D|) * q ^ 2| ≤ w ^ 2 / (4 * |F.D|) ∧
    |F.w₁ * F.w₂ * (2 * F.shape (x - s₀) * F.slope (x - s₀)) / (4 * |F.D|) * q ^ 2| ≤ w * w' / (2 * |F.D|) := by
  have m : x - s₀ ∈ Icc 0 T := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have f1 := h.field _ m
  have f2 := h.slope _ m
  have D0 := abs_pos.2 F.D_ne
  have w1 := F.w₁_nonneg
  have w2 := F.w₂_nonneg
  have q0 := h.q_nonneg
  obtain ⟨z, hz⟩ : ∃ z, z = (F.w₁ + F.w₂) / 2 := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have am : F.w₁ * F.w₂ ≤ z ^ 2 := by rw [hz]; nlinarith [sq_nonneg (F.w₁ - F.w₂)]
  rw [← hz] at f1 f2
  have n1 : 0 ≤ z * |F.shape (x - s₀)| * q := by positivity
  have n2 : 0 ≤ z * |F.slope (x - s₀)| * q := by positivity
  constructor
  · rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg w1, abs_of_nonneg w2, abs_of_nonneg (sq_nonneg q), abs_of_pos (show 0 < 4 * |F.D| by positivity), abs_of_nonneg (sq_nonneg (F.shape _)), ← sq_abs (F.shape _)]
    calc _ ≤ z ^ 2 * |F.shape (x - s₀)| ^ 2 / (4 * |F.D|) * q ^ 2 := by gcongr
      _ = (z * |F.shape (x - s₀)| * q) ^ 2 / (4 * |F.D|) := by ring
      _ ≤ _ := by gcongr
  · rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg w1, abs_of_nonneg w2, abs_of_nonneg (sq_nonneg q), abs_of_pos (show 0 < 4 * |F.D| by positivity), abs_mul, abs_mul, abs_two]
    calc _ ≤ z ^ 2 * (2 * |F.shape (x - s₀)| * |F.slope (x - s₀)|) / (4 * |F.D|) * q ^ 2 := by gcongr
      _ = (z * |F.shape (x - s₀)| * q) * (z * |F.slope (x - s₀)| * q) / (2 * |F.D|) := by field_simp; ring
      _ ≤ _ := by gcongr; exact h.w_nonneg

/-- **Few atoms go to the next rung.** -/
lemma norm_next_le {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + T)) {j : ρ} {b : Fin 2} (hj : r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1) (only : ∀ b' : Fin 2, b' ≠ b → hop (φ₁ - φ₂) (r j) (![0, 1] b') = 0) :
    ‖∫ x in s₀..s, twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q x) x (shifted F s₀ q a x) (.inr (.inl j))‖ ≤ lightSpill w w' |F.D| G T := by
  have oth : ∀ b' : Fin 2, ¬r j = ![0, 1] b' := fun b' => by
    have := h.rungs.other j; fin_cases b' <;> simp [this]
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun x => F.w₁ * F.w₂ * F.shape (x - s₀) ^ 2 / (4 * |F.D|) * q ^ 2 := ⟨_, rfl⟩
  have e : ∀ x, twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q x) x (shifted F s₀ q a x) (.inr (.inl j)) = (-Complex.I * hop (φ₁ - φ₂) (r j) (![0, 1] b)) *
      ((p x : ℂ) * (ph (x * (En (.inr (.inl j)) - En (.inl b))) * shifted (ρ := ρ) (ε := ε) F s₀ q a x (.inl b))) := fun x => by
    rw [twoSteps_shifted h.rungs En s₀ q a x (n := r j) rfl, Finset.sum_eq_single b (fun b' _ hb' => by rw [only b' hb', ite_eq_right (oth b')]; simp) fun h => absurd (Finset.mem_univ _) h,
      ite_eq_right (oth b), hp, shifted, Sum.elim_inl]
    ring
  have sub : ∀ x ∈ Icc s₀ s, x ∈ Icc s₀ (s₀ + T) := fun x hx => ⟨hx.1, hx.2.trans hs.2⟩
  have g := h.gap j b hj
  have dp : ∀ x, HasDerivAt p (F.w₁ * F.w₂ * (2 * F.shape (x - s₀) * F.slope (x - s₀)) / (4 * |F.D|) * q ^ 2) x := fun x => by
    rw [hp]
    have d := (((((F.deriv (x - s₀)).comp x ((hasDerivAt_id x).sub_const s₀)).pow 2).const_mul (F.w₁ * F.w₂)).div_const (4 * |F.D|)).mul_const (q ^ 2)
    refine d.congr_deriv ?_
    simp
  have k := norm_integral_fast_le (p := p) (w := fun x => shifted (ρ := ρ) (ε := ε) F s₀ q a x (.inl b)) (w' := fun x => twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q x) x (shifted F s₀ q a x) (.inl b))
    (ν := En (.inr (.inl j)) - En (.inl b)) (m := w ^ 2 / (4 * |F.D|)) (m' := w * w' / (2 * |F.D|)) (D := w ^ 2 / |F.D|) (h.gap_pos.trans_le g) hs.1 dp (continuous_shifted h.cont _)
    (fun x hx => hasDeriv_shifted h.rungs En (h.ideal x ⟨hx.1, hx.2.trans_le hs.2⟩) b) (fun x hx => by rw [hp]; exact (h.strength_le (sub x hx)).1) (fun x hx => (h.strength_le (sub x hx)).2)
    (fun x hx => h.norm_shifted_apply_le (sub x hx) b) fun x hx => (PiLp.norm_apply_le (vec _) (Sum.inl b)).trans (h.norm_twoSteps_shifted_le (sub x (Ico_subset_Icc_self hx)))
  simp only [e]
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_hop_le _ _ _)).trans (k.trans ?_)
  have := h.w_nonneg; have := h.w'_nonneg; have D0 := abs_pos.2 F.D_ne; have G0 := h.gap_pos
  have T0 : 0 ≤ s - s₀ := by linarith [hs.1]
  have T1 : s - s₀ ≤ T := by linarith [hs.2]
  rw [lightSpill, show w ^ 2 / (2 * |F.D|) = 2 * (w ^ 2 / (4 * |F.D|)) by field_simp; ring]
  have T2 := h.T_nonneg
  gcongr

/-- No atom goes further than one step at once. -/
lemma step_eq_zero {j : ρ} (h1 : r j ≠ -1) (h2 : r j ≠ 2) (x : ℝ) : twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q x) x (shifted F s₀ q a x) (.inr (.inl j)) = 0 := by
  have o := h.rungs.other j
  rw [twoSteps_shifted h.rungs En s₀ q a x (n := r j) rfl, Finset.sum_eq_zero, mul_zero]
  intro b _
  have e1 : ¬r j = ![0, 1] b := by fin_cases b <;> simp [o]
  have e2 : hop (φ₁ - φ₂) (r j) (![0, 1] b) = 0 := by
    obtain ⟨o1, o2⟩ := o
    fin_cases b
    · exact hop_eq_zero (by simp only [Fin.zero_eta, Matrix.cons_val_zero]; omega) (by simp only [Fin.zero_eta, Matrix.cons_val_zero]; omega)
    · exact hop_eq_zero (by simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega) (by simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega)
  rw [e2, ite_eq_right e1]; simp

/-- **Few atoms leave the two states.** -/
lemma norm_beyond_le {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + T)) : ‖vec (beyond F φ₁ φ₂ r m En s₀ q a s)‖ ≤ 2 * lightSpill w w' |F.D| G T := by
  classical
  have x0 := h.spill_nonneg
  have one : ∀ j, ‖beyond F φ₁ φ₂ r m En s₀ q a s (.inr (.inl j))‖ ≤ (if r j = -1 then lightSpill w w' |F.D| G T else 0) + if r j = 2 then lightSpill w w' |F.D| G T else 0 := fun j => by
    have o := h.rungs.other j
    simp only [beyond, Sum.elim_inr, Sum.elim_inl]
    by_cases h1 : r j = -1
    · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero]
      refine h.norm_next_le hs (b := 0) (.inr (by simp [h1])) fun b' hb' => ?_
      fin_cases b'
      · exact absurd rfl hb'
      · exact hop_eq_zero (by simp [h1]) (by simp [h1])
    by_cases h2 : r j = 2
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      refine h.norm_next_le hs (b := 1) (.inl (by simp [h2])) fun b' hb' => ?_
      fin_cases b'
      · exact hop_eq_zero (by simp [h2]) (by simp [h2])
      · exact absurd rfl hb'
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    refine le_of_eq (norm_eq_zero.2 ?_)
    simp [h.step_eq_zero h1 h2]
  rw [norm_vec, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have z1 : ∀ i, beyond F φ₁ φ₂ r m En s₀ q a s (.inl i) = 0 := fun i => rfl
  have z2 : ∀ e, beyond F φ₁ φ₂ r m En s₀ q a s (.inr (.inr e)) = 0 := fun e => rfl
  simp only [z1, z2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, add_zero]
  refine (Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩).trans ?_
  refine (Finset.sum_le_sum fun j _ => one j).trans ?_
  rw [Finset.sum_add_distrib, two_mul]
  exact add_le_add (sum_ite_le_of_unique (fun i j hi hj => h.rungs.near (hi.trans hj.symm)) x0) (sum_ite_le_of_unique (fun i j hi hj => h.rungs.near (hi.trans hj.symm)) x0)

/-- Only the next rungs are in the guess. -/
lemma beyond_support (s : ℝ) {j : ρ} (hj : beyond F φ₁ φ₂ r m En s₀ q a s (.inr (.inl j)) ≠ 0) : -1 ≤ r j ∧ r j ≤ 2 := by
  by_contra c
  refine hj ?_
  simp only [beyond, Sum.elim_inr, Sum.elim_inl]
  simp [h.step_eq_zero (j := j) (by omega) (by omega)]

/-- **A pulse of light is an ideal pulse with a light shift**, up to the part `lightOff` of the amplitude. `f` are the amplitudes of the atom in all its states, and of everything that the excited states go on to. -/
theorem near {f : ℝ → Fin 2 ⊕ (ρ ⊕ ε) → ℂ} (cf : ContinuousOn f (Icc s₀ (s₀ + T))) (df : ∀ s ∈ Ico s₀ (s₀ + T), HasDerivWithinAt f (lightRate En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (f s) + through (onFar (K s)) (f s)) (Ici s) s)
    (start : f s₀ = shifted F s₀ q a s₀) : ‖vec (f (s₀ + T)) - vec (shifted F s₀ q a (s₀ + T))‖ ≤ lightOff w w' |F.D| (ν + β) G T := by
  have hs : s₀ ≤ s₀ + T := by linarith [h.T_nonneg]
  have w0 := h.w_nonneg
  have D0 := abs_pos.2 F.D_ne
  obtain ⟨X, hX⟩ : ∃ X, X = lightSpill w w' |F.D| G T := ⟨_, rfl⟩
  have far : ∀ (s : ℝ) (i : Fin 2 ⊕ (ρ ⊕ ε)), nearRung r i = none → shifted F s₀ q a s i + beyond F φ₁ φ₂ r m En s₀ q a s i = 0 := fun s i hi => by
    rcases i with i | j | e
    · simp [nearRung] at hi
    · simp [nearRung] at hi
    · simp [shifted, beyond]
  have k := elimination (far := fun i => nearRung r i = none) (c := F.coupleAt φ₁ φ₂ r m s₀ q) (c' := F.coupleSlope φ₁ φ₂ r m s₀ q) (E := En) (R := w ^ 2 / |F.D| * (2 * X)) (N := 1 + 2 * X) (N' := w ^ 2 / |F.D|) F.D_ne hs
    (fun s k i hc => by
      obtain ⟨-, h2, b, h3⟩ := couple_ne_zero F φ₁ φ₂ (left_ne_zero_of_mul hc)
      exact ⟨h2, by rw [h3]; simp⟩)
    (fun s _ k i => hasDerivAt_coupleAt s₀ q s k i) (fun s hs => (h.band hs).1) (fun s hs => h.band_slope hs) w0 h.w'_nonneg h.ν_nonneg h.β_nonneg
    (fun s i j => by rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [onFar, map_zero]; exact h.symm s i j)
    (fun s hs x hx => by
      rw [norm_through_onFar]
      refine (h.passOn s hs _ fun e he => hx _ fun i => ?_).trans (mul_le_mul_of_nonneg_left ?_ h.β_nonneg)
      · have c : F.couple φ₁ φ₂ r m (.inr (.inr e)) i = 0 := by simp [LightFields.couple, farRung, he]
        rw [LightFields.coupleAt, c, zero_mul]
      · rw [norm_vec, norm_vec, Fintype.sum_sum_type, Fintype.sum_sum_type]
        refine Real.sqrt_le_sqrt ?_
        have p1 : 0 ≤ ∑ i, ‖x (.inl i)‖ ^ 2 := by positivity
        have p2 : 0 ≤ ∑ i, ‖x (.inr (.inl i))‖ ^ 2 := by positivity
        linarith) cf df
    (y := fun s => shifted F s₀ q a s + beyond F φ₁ φ₂ r m En s₀ q a s) (y' := fun s => twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (shifted F s₀ q a s))
    (r := fun s => -twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (beyond F φ₁ φ₂ r m En s₀ q a s)) ?_ (fun s hs => hasDeriv_guess h.rungs En h.cont (h.ideal s hs)) far (fun s i j => by
      rcases i with i | i | i <;> rcases j with j | j | j <;> simp [onFar, shifted, beyond]) ?_
    (fun s _ i => by rw [twoSteps_add, Pi.neg_apply]; ring) ?_ ?_ ?_ fun s hs => h.norm_twoSteps_shifted_le (Ico_subset_Icc_self hs)
  · have last := h.norm_beyond_le (right_mem_Icc.2 hs)
    rw [← hX] at last
    have e : vec (f (s₀ + T)) - vec (shifted F s₀ q a (s₀ + T)) = (vec (f (s₀ + T)) - vec (shifted F s₀ q a (s₀ + T) + beyond F φ₁ φ₂ r m En s₀ q a (s₀ + T))) + vec (beyond F φ₁ φ₂ r m En s₀ q a (s₀ + T)) := by
      ext i; simp; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add k last).trans_eq ?_)
    rw [lightOff, ← hX]; ring
  · refine continuousOn_pi.2 fun i => ((continuous_shifted h.cont i).continuousOn).add ?_
    rcases i with i | j | e
    · exact continuousOn_const
    · have c := continuous_twoSteps_shifted (F := F) (φ₁ := φ₁) (φ₂ := φ₂) (r := r) (m := m) En (s₀ := s₀) (q := q) h.cont (.inr (.inl j))
      exact (intervalIntegral.continuous_primitive (fun x y => c.intervalIntegrable x y) s₀).continuousOn
    · exact continuousOn_const
  · rw [start]
    funext i
    rcases i with i | j | e <;> simp [beyond]
  · intro s hs
    have b := h.band (Ico_subset_Icc_self hs)
    have e : vec (-twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (beyond F φ₁ φ₂ r m En s₀ q a s)) = -vec (twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (beyond F φ₁ φ₂ r m En s₀ q a s)) := by ext i; simp
    rw [e, norm_neg, hX]
    exact (norm_twoSteps_le w0 En b.1 b.2 s _).trans (mul_le_mul_of_nonneg_left (h.norm_beyond_le (Ico_subset_Icc_self hs)) (by positivity))
  · intro s _ k i hc hy
    obtain ⟨⟨c, h1⟩, -, n, h3⟩ := couple_ne_zero F φ₁ φ₂ (left_ne_zero_of_mul hc)
    rcases k with k | k | k
    · simp [farRung] at h1
    · simp [farRung] at h1
    have h1 : m k = some c := h1
    have near : -1 ≤ n ∧ n ≤ 2 := by
      rcases i with i | j | e
      · simp only [nearRung, Sum.elim_inl, Option.some.injEq] at h3
        fin_cases i <;> simp at h3 <;> omega
      · have e3 : r j = n := by simpa [nearRung] using h3
        rw [← e3]
        exact h.beyond_support s (by simpa [shifted] using hy)
      · simp [nearRung] at h3
    refine h.drift k c i n h1 h3 near.1 near.2 ?_
    by_contra o
    push Not at o
    refine left_ne_zero_of_mul hc ?_
    simp only [LightFields.couple, farRung, h3, h1, Sum.elim_inr]
    exact F.amp_eq_zero o.1 o.2
  · intro s hs
    have e : vec (shifted F s₀ q a s + beyond F φ₁ φ₂ r m En s₀ q a s) = vec (shifted F s₀ q a s) + vec (beyond F φ₁ φ₂ r m En s₀ q a s) := by ext i; simp
    rw [e, hX]
    exact (norm_add_le _ _).trans (add_le_add (h.norm_shifted_le hs) (h.norm_beyond_le hs))

end InLight

end Pulse

end PhyslibColdAtoms.Scattering
