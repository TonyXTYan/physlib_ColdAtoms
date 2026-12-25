/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderMotion
import PhyslibColdAtoms.Scattering.PulseSolutions

/-!
# A laser beam that reaches a whole ladder of momentum states

## Overview

Bragg beams give an atom the momentum `p' - p` in each step, so they connect not only the momenta `κ + p` and `κ + p'`, but all `κ + p + n(p' - p)` with an integer rung `n`. The two states of the
experiment are the rungs `0` and `1`. This file writes the equation of motion for the two states and any finite set of further rungs. It solves it exactly for quiet lasers, which send atoms to the further
rungs but never act on them there.

## Key results

* `ladder` : **the lasers on a ladder**, with the same strength for each step up or down.
* `Lasers.quiet` : the same lasers without an effect on the atoms that went astray.
* `Lasers.stray` : the amplitudes that go astray, as a time integral over the pulse.
* `Lasers.quiet_turns`, `ladder_turns` : **the matrix of quiet lasers at a known place**: the pulse matrix for the two states, and the stray amplitudes.
* `switched_ladder` : the lasers are switched on and off, so the equation of motion has solutions.

## Hypotheses

Finitely many further rungs. Each step has the same strength and the same beam, as for Bragg beams that are far from the atomic resonance.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate Interval

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] {ρ : Type*} [Fintype ρ]

/-! ## A. Two states and the others -/

namespace Lasers

/-- The lasers without the other states. -/
def two (L : Lasers (Fin 2 ⊕ ρ) S) : Lasers (Fin 2) S := ⟨fun i => L.energy (.inl i), fun i j => L.strength (.inl i) (.inl j), fun i j => L.profile (.inl i) (.inl j)⟩

/-- Lasers that let an atom go to the other states, but never act on it there. -/
def quiet (L : Lasers (Fin 2 ⊕ ρ) S) : Lasers (Fin 2 ⊕ ρ) S := ⟨L.energy, fun i j s => j.elim (fun _ => L.strength i j s) fun _ => 0, L.profile⟩

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ρ] in
lemma Regular.quiet {L : Lasers (Fin 2 ⊕ ρ) S} {A B : ℝ} (h : L.Regular A B) (hA : 0 ≤ A) : L.quiet.Regular A B :=
  ⟨h.energy, h.profile, fun i j s => by
    rcases j with j | j
    · exact h.strength_le i (.inl j) s
    · simpa [Lasers.quiet] using hA, h.profile_le⟩

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ρ] in
lemma Regular.two {L : Lasers (Fin 2 ⊕ ρ) S} {A B : ℝ} (h : L.Regular A B) : L.two.Regular A B :=
  ⟨fun _ => h.energy _, fun _ _ => h.profile _ _, fun _ _ s => h.strength_le _ _ s, fun _ _ v => h.profile_le _ _ v⟩

/-- The rate at which an atom at the place `u κ` goes from the two states to the state `q`. -/
noncomputable def strayRate (L : Lasers (Fin 2 ⊕ ρ) S) (u : S → S) (σ₀ σ₁ : ℝ) (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (q : ρ) (b : Fin 2) (κ : S) (r : ℝ) : ℂ :=
  ∑ a, L.strength (.inr q) (.inl a) r * (L.profile (.inr q) (.inl a) (u κ) * ph (r * (L.energy (.inr q) κ - L.energy (.inl a) κ)) * W (max σ₀ (min r σ₁)) κ a b)

/-- **The amplitude of the atoms that went to the state `q`.** -/
noncomputable def stray (L : Lasers (Fin 2 ⊕ ρ) S) (u : S → S) (σ₀ σ₁ : ℝ) (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (q : ρ) (b : Fin 2) (s : ℝ) (κ : S) : ℂ :=
  -Complex.I * ∫ r in σ₀..s, L.strayRate u σ₀ σ₁ W q b κ r

/-- The matrix of the two states and what goes to the others. -/
noncomputable def spread [DecidableEq ρ] (L : Lasers (Fin 2 ⊕ ρ) S) (u : S → S) (σ₀ σ₁ : ℝ) (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) (κ : S) :
    Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ := Matrix.fromBlocks (W s κ) 0 (Matrix.of fun q b => L.stray u σ₀ σ₁ W q b s κ) 1

section Turns

variable [DecidableEq ρ] {L : Lasers (Fin 2 ⊕ ρ) S} {A B : ℝ} {u : S → S} {σ₀ σ₁ : ℝ} {W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ}

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] in
/-- **The quiet lasers at a known place**: the two states turn as without the others. -/
theorem quiet_turns (hL : L.Regular A B) (hA : 0 ≤ A) (cu : Measurable u) (h01 : σ₀ ≤ σ₁) (ms : ∀ i j, Measurable (L.strength i j))
    (rs : ∀ i j s, ContinuousWithinAt (L.strength i j) (Ici s) s) (h : L.two.Turns u σ₀ σ₁ W) : L.quiet.Turns u σ₀ σ₁ (L.spread u σ₀ σ₁ W) := by
  obtain ⟨C, hC⟩ := h.bdd
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hL.profile_le (.inl 0) (.inl 0) 0)
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun r => max σ₀ (min r σ₁) := ⟨_, rfl⟩
  have cc : Continuous c := by rw [hc]; fun_prop
  have mc : ∀ r, c r ∈ Icc σ₀ σ₁ := fun r => by rw [hc]; exact ⟨le_max_left _ _, max_le h01 (min_le_right _ _)⟩
  have ec : ∀ r ∈ Icc σ₀ σ₁, c r = r := fun r hr => by simp only [hc]; rw [min_eq_left hr.2, max_eq_right hr.1]
  have cp : Continuous ph := by unfold ph; fun_prop
  -- the smooth part of the rate
  obtain ⟨k, hk⟩ : ∃ k : ρ → Fin 2 → Fin 2 → S → ℝ → ℂ, k = fun q b a κ r =>
      L.profile (.inr q) (.inl a) (u κ) * ph (r * (L.energy (.inr q) κ - L.energy (.inl a) κ)) * W (c r) κ a b := ⟨_, rfl⟩
  have ck : ∀ q b a κ, Continuous (k q b a κ) := fun q b a κ => by
    rw [hk]
    exact (continuous_const.mul (cp.comp (by fun_prop))).mul (continuousOn_univ.1 ((h.cont κ a b).comp cc.continuousOn fun r _ => mc r))
  have mk : ∀ q b a r, Measurable fun κ => k q b a κ r := fun q b a r => by
    rw [hk]
    exact (((hL.profile _ _).measurable.comp cu).mul (cp.measurable.comp (((hL.energy _).sub (hL.energy _)).measurable.const_mul r))).mul (h.meas _ a b)
  have nk : ∀ q b a κ r, ‖k q b a κ r‖ ≤ B * C := fun q b a κ r => by
    rw [hk]
    simp only [norm_mul, norm_ph, mul_one]
    exact mul_le_mul (hL.profile_le _ _ _) (hC _ (mc r) κ a b) (norm_nonneg _) B0
  have eR : ∀ q b κ, L.strayRate u σ₀ σ₁ W q b κ = fun r => ∑ a, L.strength (.inr q) (.inl a) r * k q b a κ r := fun q b κ => by
    funext r; rw [strayRate, hk, hc]
  have mR : ∀ q b κ, Measurable (L.strayRate u σ₀ σ₁ W q b κ) := fun q b κ => by
    rw [eR]; exact Finset.measurable_sum _ fun a _ => (ms _ _).mul (ck q b a κ).measurable
  have nR : ∀ q b κ r, ‖L.strayRate u σ₀ σ₁ W q b κ r‖ ≤ 2 * (A * (B * C)) := fun q b κ r => by
    rw [eR]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * (B * C)) fun a _ => ?_).trans_eq (by simp))
    rw [norm_mul]
    exact mul_le_mul (hL.strength_le _ _ _) (nk q b a κ r) (norm_nonneg _) hA
  have iR : ∀ q b κ x y, IntervalIntegrable (L.strayRate u σ₀ σ₁ W q b κ) volume x y := fun q b κ x y =>
    (intervalIntegrable_const (c := 2 * (A * (B * C)))).mono_fun' (mR q b κ).aestronglyMeasurable (ae_of_all _ fun r => nR q b κ r)
  have dR : ∀ q b κ, ∀ s ∈ Ico σ₀ σ₁, HasDerivWithinAt (fun s => L.stray u σ₀ σ₁ W q b s κ) (-Complex.I * L.strayRate u σ₀ σ₁ W q b κ s) (Ici s) s := fun q b κ s hs => by
    refine HasDerivWithinAt.const_mul _ (intervalIntegral.integral_hasDerivWithinAt_right (iR q b κ _ _) ((mR q b κ).stronglyMeasurable.stronglyMeasurableAtFilter) ?_)
    have w : ContinuousWithinAt (L.strayRate u σ₀ σ₁ W q b κ) (Ici s) s := by
      rw [eR]
      exact tendsto_finsetSum _ fun a _ => ((rs (.inr q) (.inl a) s).mul (ck q b a κ).continuousWithinAt).tendsto
    exact w.mono Ioi_subset_Ici_self
  have e11 : ∀ s κ a b, L.spread u σ₀ σ₁ W s κ (.inl a) (.inl b) = W s κ a b := fun _ _ _ _ => rfl
  have e12 : ∀ s κ a q, L.spread u σ₀ σ₁ W s κ (.inl a) (.inr q) = 0 := fun _ _ _ _ => rfl
  have e21 : ∀ s κ q b, L.spread u σ₀ σ₁ W s κ (.inr q) (.inl b) = L.stray u σ₀ σ₁ W q b s κ := fun _ _ _ _ => rfl
  have e22 : ∀ s κ q q', L.spread u σ₀ σ₁ W s κ (.inr q) (.inr q') = (1 : Matrix ρ ρ ℂ) q q' := fun _ _ _ _ => rfl
  refine ⟨fun s i j => ?_, ⟨|C| + 1 + 2 * (A * (B * |C|)) * (σ₁ - σ₀), fun s hs κ i j => ?_⟩, fun κ i j => ?_, fun s hs κ i j => ?_⟩
  · rcases i with a | q <;> rcases j with b | q'
    · exact h.meas s a b
    · exact measurable_const
    · simp only [e21, stray]
      refine Measurable.const_mul ?_ _
      have j1 : Measurable (Function.uncurry fun (κ : S) (r : ℝ) => L.strayRate u σ₀ σ₁ W q b κ r) := by
        have : (Function.uncurry fun (κ : S) (r : ℝ) => L.strayRate u σ₀ σ₁ W q b κ r) = fun y : S × ℝ => ∑ a, L.strength (.inr q) (.inl a) y.2 * k q b a y.1 y.2 :=
          funext fun y => by rw [Function.uncurry, eR]
        rw [this]
        refine Finset.measurable_sum _ fun a _ => ((ms _ _).comp measurable_snd).mul ?_
        have := measurable_uncurry_of_continuous_of_measurable (u := fun (r : ℝ) (κ : S) => k q b a κ r) (fun κ => ck q b a κ) (fun r => mk q b a r)
        exact this.comp measurable_swap
      simp only [intervalIntegral]
      exact (j1.stronglyMeasurable.integral_prod_right'.measurable).sub (j1.stronglyMeasurable.integral_prod_right'.measurable)
    · simp only [e22]; exact measurable_const
  · have C0 : 0 ≤ 2 * (A * (B * |C|)) * (σ₁ - σ₀) := mul_nonneg (by positivity) (sub_nonneg.2 h01)
    rcases i with a | q <;> rcases j with b | q'
    · rw [e11]; linarith [hC s hs κ a b, le_abs_self C]
    · rw [e12, norm_zero]; positivity
    · rw [e21, stray, norm_mul, norm_neg, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * (A * (B * |C|))) fun r _ => (nR q b κ r).trans ?_).trans ?_
      · have := le_abs_self C
        gcongr
      · rw [abs_of_nonneg (sub_nonneg.2 hs.1)]
        have : 2 * (A * (B * |C|)) * (s - σ₀) ≤ 2 * (A * (B * |C|)) * (σ₁ - σ₀) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
        linarith [abs_nonneg C]
    · rw [e22]
      have : ‖(1 : Matrix ρ ρ ℂ) q q'‖ ≤ 1 := by
        rcases eq_or_ne q q' with rfl | hq
        · simp
        · simp [Matrix.one_apply_ne hq]
      linarith [abs_nonneg C]
  · rcases i with a | q <;> rcases j with b | q'
    · exact h.cont κ a b
    · exact continuousOn_const
    · simp only [e21, stray]
      refine continuousOn_const.mul ?_
      exact (intervalIntegral.continuous_primitive (fun x y => iR q b κ x y) σ₀).continuousOn
    · simp only [e22]; exact continuousOn_const
  · rw [Fintype.sum_sum_type]
    have zero : ∀ x : ρ, L.quiet.strength i (.inr x) s = 0 := fun x => rfl
    simp only [zero, zero_mul, Finset.sum_const_zero, add_zero]
    rcases i with a | q <;> rcases j with b | q'
    · exact h.deriv s hs κ a b
    · simp only [e12, mul_zero, Finset.sum_const_zero]
      exact hasDerivWithinAt_const _ _ _
    · simp only [e21, e11]
      refine (dR q b κ s hs).congr_deriv ?_
      rw [eR, hk]
      simp only [ec s (Ico_subset_Icc_self hs), quiet, Sum.elim_inl]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp only [e22, e12, mul_zero, Finset.sum_const_zero]
      exact hasDerivWithinAt_const _ _ _

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup S] [MeasurableSpace S] [BorelSpace S] [Fintype ρ] in
/-- At the start no atom has gone astray. -/
lemma spread_start (h : ∀ κ, W σ₀ κ = 1) (κ : S) : L.spread u σ₀ σ₁ W σ₀ κ = 1 := by
  rw [spread, h, ← Matrix.fromBlocks_one]
  congr 1
  ext q b
  simp [stray]

end Turns

end Lasers

/-! ## B. The ladder -/

/-- The laser phase of a step from the rung `n` to the rung `m`, zero for all but neighbours. -/
noncomputable def hop (φ : ℝ) (m n : ℤ) : ℂ := if m = n + 1 then ph φ else if n = m + 1 then ph (-φ) else 0

lemma norm_hop_le (φ : ℝ) (m n : ℤ) : ‖hop φ m n‖ ≤ 1 := by
  unfold hop; split_ifs <;> simp [norm_ph]

lemma hop_eq_zero {φ : ℝ} {m n : ℤ} (h : m ≠ n + 1) (h' : n ≠ m + 1) : hop φ m n = 0 := by
  unfold hop; rw [ite_eq_right h, ite_eq_right h']

lemma conj_hop (φ : ℝ) (m n : ℤ) : conj (hop φ m n) = hop φ n m := by
  unfold hop
  split_ifs with h1 h2 h2
  · omega
  · exact conj_ph _
  · rw [conj_ph, neg_neg]
  · simp

/-- The rungs of all states: `0` and `1` for the two states of the pulse. -/
def rungs (rung : ρ → ℤ) : Fin 2 ⊕ ρ → ℤ := Sum.elim ![0, 1] rung

/-- **A laser beam on a ladder of momentum states.** Each step up or down the ladder has the same strength. `energy` are the energies over `ħ` in the frame that turns with the lasers. -/
noncomputable def ladder (energy : Fin 2 ⊕ ρ → S → ℝ) (rung : ρ → ℤ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) : Lasers (Fin 2 ⊕ ρ) S where
  energy := energy
  strength i j s := hop φ (rungs rung i) (rungs rung j) * ((if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) / 2 else 0 : ℝ) : ℂ)
  profile _ _ v := g v

section Ladder

variable {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PulseShape} {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {u : S → S}

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ρ] in
/-- Its two states by themselves are those of `beam`. -/
lemma ladder_two : (ladder energy rung P s₀ g φ).two = beam (fun a => energy (.inl a)) P s₀ g φ := by
  have e : ∀ i j : Fin 2, hop φ (rungs rung (.inl i)) (rungs rung (.inl j)) = (!![0, ph (-φ); ph φ, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hop, rungs]
  unfold Lasers.two ladder beam
  simp only [e]

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ρ] in
lemma ladder_regular (cE : ∀ i, Continuous (energy i)) (cg : Continuous g) (g0 : ∀ v, 0 ≤ g v) {B : ℝ} (hB : ∀ v, g v ≤ B) :
    ∃ A, 0 ≤ A ∧ (ladder energy rung P s₀ g φ).Regular A B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (P.cont.continuousOn (s := Icc 0 P.duration))
  refine ⟨|C|, abs_nonneg _, cE, fun _ _ => Complex.continuous_ofReal.comp cg, fun i j s => ?_, fun _ _ v => ?_⟩
  · rw [ladder, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_hop_le _ _ _)).trans ?_
    rw [Complex.norm_real]
    split_ifs with h
    · have h2 := hC (s - s₀) ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [norm_div, Real.norm_ofNat]
      have := le_abs_self C
      linarith [norm_nonneg (P.strength (s - s₀))]
    · simp
  · change ‖((g v : ℝ) : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_of_nonneg (g0 v)]; exact hB v

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ρ] in
lemma ladder_hermitian : (ladder energy rung P s₀ g φ).Hermitian := fun i j s v => by
  simp only [ladder, map_mul, conj_hop, Complex.conj_ofReal]

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ρ] in
lemma switched_ladder : Lasers.Switched fun s i j => (ladder energy rung P s₀ g φ).strength i j s :=
  (Lasers.switched_cut (p := fun s => P.strength (s - s₀) / 2) ((P.cont.comp (by fun_prop)).div_const 2) s₀ (s₀ + P.duration)).map
    (u := fun x : ℝ => fun i j => hop φ (rungs rung i) (rungs rung j) * (x : ℂ)) (by fun_prop)

/-- Just after a switch the strength is the new one. -/
lemma Lasers.Switched.right {V : Type*} [TopologicalSpace V] {f : ℝ → V} (h : Lasers.Switched f) (s : ℝ) : ContinuousWithinAt f (Ici s) s := by
  obtain ⟨⟨ε, hε, g, cg, eg⟩, -⟩ := h s
  refine cg.continuousWithinAt.congr_of_eventuallyEq ?_ (eg ⟨le_rfl, by linarith⟩)
  filter_upwards [Ico_mem_nhdsGE (show s < s + ε by linarith)] with r hr using eg hr

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ρ] in
lemma measurable_ladder (i j : Fin 2 ⊕ ρ) : Measurable ((ladder energy rung P s₀ g φ).strength i j) := by
  refine Measurable.const_mul (Complex.measurable_ofReal.comp (Measurable.ite measurableSet_Ico ?_ measurable_const)) _
  exact ((P.cont.comp (by fun_prop : Continuous fun s => s - s₀)).div_const 2).measurable

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] in
/-- **The quiet ladder at a known place**: the pulse of the two states, and what it sends to the others. -/
theorem ladder_turns [DecidableEq ρ] (cE : ∀ i, Continuous (energy i)) (cg : Continuous g) (g0 : ∀ v, 0 ≤ g v) {B : ℝ} (hB : ∀ v, g v ≤ B) (cu : Continuous u) {σ₀ σ₁ : ℝ} (h01 : σ₀ ≤ σ₁) :
    (ladder energy rung P s₀ g φ).quiet.Turns u σ₀ σ₁ ((ladder energy rung P s₀ g φ).spread u σ₀ σ₁ (beamMatrix (fun a => energy (.inl a)) P s₀ g0 φ u)) := by
  obtain ⟨A, hA, R⟩ := ladder_regular (rung := rung) (P := P) (s₀ := s₀) (φ := φ) cE cg g0 hB
  refine Lasers.quiet_turns R hA cu.measurable h01 measurable_ladder (fun i j s => ?_) ?_
  · exact (continuous_apply j).continuousAt.comp_continuousWithinAt ((continuous_apply i).continuousAt.comp_continuousWithinAt (switched_ladder.right s))
  · rw [ladder_two]; exact beam_turns (fun a => cE _) cg g0 cu σ₀ σ₁

end Ladder

end PhyslibColdAtoms.Scattering
