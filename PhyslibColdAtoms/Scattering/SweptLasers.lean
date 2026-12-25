/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderCounts

/-!
# Lasers with a phase that wanders during a pulse

## Overview

So far the lasers had one frequency during a pulse. A real laser is swept or noisy. Its phase at the time `s` is then `φ + ϑ s`, with a wander `ϑ` whose derivative is how far the frequency is off. In the
equation of motion only the strength of the laser changes: a step up the ladder gets the further phase `ϑ s` and a step down the opposite one. The energies stay those of the right frequency.

Two lasers whose strengths are close move the atoms nearly alike, at all times and for any number of states. This bound needs no long flight and no small Doppler shift.

## Key results

* `sizeOf₂_lasers_le` : **how far the atoms in two different lasers get away from each other.**
* `swept` : a laser beam on a ladder of momentum states whose phase wanders.
* `wanderArea` : the area `∫ Ω|ϑ|` of a pulse with its wander, which bounds what the wander does. For a pulse of the duration `d` with the largest Rabi frequency `m` it is at most `m d` times
  - `θ` for a wander of at most `θ` (`wanderArea_le_const`),
  - `N d/4` for a frequency that is off by at most `N` (`driftPhase`, `wanderArea_drift_le`),
  - `|r| d²/24` for a linear sweep at the rate `r` (`wanderArea_sweep_le`).

## Hypotheses

The same wander for all atoms in the beam and for all steps of the ladder. It is a given function of time, so the atoms don't act back on the laser.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. Two lasers with different strengths -/

section Compare

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι]

/-- How differently two lasers push the same atoms, in the mean square. The bound doesn't grow with the number of states. -/
lemma sizeOf₂_push_sub_le {L L' : Lasers ι S} {A B : ℝ} (B0 : 0 ≤ B) (hL : L.Regular A B) (e1 : L'.energy = L.energy) (e2 : L'.profile = L.profile) (T : ℝ) {s C : ℝ} (C0 : 0 ≤ C)
    (row : ∀ i, ∑ j, ‖L.strength i j s - L'.strength i j s‖ ≤ C) (col : ∀ j, ∑ i, ‖L.strength i j s - L'.strength i j s‖ ≤ C) (x : ι → Packet S) :
    sizeOf₂ (L.push T s x - L'.push T s x) ≤ B * C * sizeOf₂ x := by
  have m : ∀ i, Measurable fun κ => s * L.energy i κ := fun i => (hL.energy i).measurable.const_mul s
  have one : ∀ i, ‖(L.push T s x - L'.push T s x) i‖ ≤ ∑ j, ‖L.strength i j s - L'.strength i j s‖ * (B * ‖x j‖) := fun i => by
    rw [Pi.sub_apply, Lasers.push, Lasers.push, e1, e2, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← sub_smul, norm_smul, norm_mult_ph (m i)]
    refine mul_le_mul_of_nonneg_left ((norm_atPlace_le (hL.profile i j).measurable (hL.profile_le i j) T _).trans_eq ?_) (norm_nonneg _)
    rw [norm_mult_ph (θ := fun κ => -(s * L.energy j κ)) (m j).neg]
  calc _ ≤ Real.sqrt (∑ i, (∑ j, ‖L.strength i j s - L'.strength i j s‖ * (B * ‖x j‖)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (one i) 2)
    _ ≤ C * Real.sqrt (∑ j, (B * ‖x j‖) ^ 2) := sqrt_sum_sq_le (fun _ _ => norm_nonneg _) row col C0 _
    _ = _ := by simp only [mul_pow, ← Finset.mul_sum]; rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq B0, sizeOf₂]; ring

/-- **How far the atoms in two different lasers get away from each other**, at any time and for any number of states. `c s` bounds the difference of the strengths. -/
theorem sizeOf₂_lasers_le {L L' : Lasers ι S} {A B : ℝ} (B0 : 0 ≤ B) (hL : L.Regular A B) (hH : L.Hermitian) (hL' : L'.Regular A B) (hH' : L'.Hermitian) (e1 : L'.energy = L.energy)
    (e2 : L'.profile = L.profile) {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {a a' : ℝ → ι → Packet S} (ha : L.Moves T s₀ s₁ a) (ha' : L'.Moves T s₀ s₁ a') {c H : ℝ → ℝ} (c0 : ∀ s, 0 ≤ c s)
    (cH : ContinuousOn H (Icc s₀ s₁)) (dH : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt H (c s) (Ici s) s)
    (row : ∀ s i, ∑ j, ‖L.strength i j s - L'.strength i j s‖ ≤ c s) (col : ∀ s j, ∑ i, ‖L.strength i j s - L'.strength i j s‖ ≤ c s) :
    sizeOf₂ (a s₁ - a' s₁) ≤ sizeOf₂ (a s₀ - a' s₀) + B * (H s₁ - H s₀) * sizeOf₂ (a' s₀) := by
  have k := sizeOf₂_le (d := fun s => a s - a' s) (e := fun s => L.push T s (a' s) - L'.push T s (a' s)) (T := T) (H := fun s => B * H s * sizeOf₂ (a' s₀))
    (H' := fun s => B * c s * sizeOf₂ (a' s₀)) hL hH hs (ha.cont.sub ha'.cont) (fun s hs => ?_) ((cH.const_mul B).mul_const _) (fun s hs => ((dH s hs).const_mul B).mul_const _) fun s hs =>
    (sizeOf₂_push_sub_le B0 hL e1 e2 T (c0 s) (row s) (col s) (a' s)).trans (mul_le_mul_of_nonneg_left (ha'.sizeOf₂_le hL' hH' ⟨hs.1, hs.2.le⟩) (mul_nonneg B0 (c0 s)))
  · refine k.trans_eq ?_
    ring
  · refine ((ha.deriv s hs).sub (ha'.deriv s hs)).congr_deriv ?_
    rw [← Lasers.push_sub]; abel

end Compare

/-! ## B. A wandering phase -/

/-- The phase of a step changes by the change of the laser phase. -/
lemma norm_hop_sub_le (φ x : ℝ) (m n : ℤ) : ‖hop (φ + x) m n - hop φ m n‖ ≤ |x| * ((if m = n + 1 then 1 else 0) + if m = n - 1 then 1 else 0) := by
  have key : ∀ y z : ℝ, ‖ph (y + z) - ph y‖ ≤ |z| := fun y z => by
    have e : ph (y + z) - ph y = ph y * (ph z - 1) := by rw [ph_add]; ring
    rw [e, norm_mul, norm_ph, one_mul]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := z)
    rwa [mul_comm, Real.norm_eq_abs] at this
  unfold hop
  split_ifs with h1 h2 h3 h4 h5 <;> try omega
  · simpa using key φ x
  · have := key (-φ) (-x)
    rw [abs_neg] at this
    rw [neg_add]; simpa using this
  · simp

lemma norm_hop_symm (φ x : ℝ) (m n : ℤ) : ‖hop (φ + x) m n - hop φ m n‖ = ‖hop (φ + x) n m - hop φ n m‖ := by
  rw [← conj_hop, ← conj_hop φ, ← map_sub, RCLike.norm_conj]

lemma sum_hop_sub_le {ι : Type*} [Fintype ι] {r : ι → ℤ} (hr : Function.Injective r) (φ x : ℝ) (n : ℤ) : ∑ i, ‖hop (φ + x) (r i) n - hop φ (r i) n‖ ≤ 2 * |x| := by
  refine (Finset.sum_le_sum fun i _ => norm_hop_sub_le φ x (r i) n).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have := mul_le_mul_of_nonneg_left (add_le_add (sum_ite_rung_le hr (n + 1)) (sum_ite_rung_le hr (n - 1))) (abs_nonneg x)
  linarith

variable {S : Type*} {ρ : Type*}

/-- **A laser beam on a ladder whose phase wanders during the pulse.** At the time `s` the laser phase is `φ + ϑ s`, so the laser frequency is off by the derivative of `ϑ`. -/
noncomputable def swept (energy : Fin 2 ⊕ ρ → S → ℝ) (rung : ρ → ℤ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) (ϑ : ℝ → ℝ) : Lasers (Fin 2 ⊕ ρ) S where
  energy := energy
  strength i j s := hop (φ + ϑ s) (rungs rung i) (rungs rung j) * ((if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) / 2 else 0 : ℝ) : ℂ)
  profile _ _ v := g v

section Swept

variable {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PulseShape} {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {ϑ : ℝ → ℝ}

/-- Without a wander it is the `ladder`. -/
lemma swept_zero : swept energy rung P s₀ g φ (fun _ => 0) = ladder energy rung P s₀ g φ := by simp [swept, ladder]

lemma swept_regular [NormedAddCommGroup S] {A B : ℝ} (h : (ladder energy rung P s₀ g φ).Regular A B) : (swept energy rung P s₀ g φ ϑ).Regular A B := by
  refine ⟨h.energy, h.profile, fun i j s => ?_, h.profile_le⟩
  have k := h.strength_le (.inl 1) (.inl 0) s
  have e : hop φ (rungs rung (.inl 1)) (rungs rung (.inl 0)) = ph φ := by simp [hop, rungs]
  rw [ladder, norm_mul, e, norm_ph, one_mul] at k
  rw [swept, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_hop_le _ _ _)).trans k

lemma swept_hermitian : (swept energy rung P s₀ g φ ϑ).Hermitian := fun i j s v => by
  simp only [swept, map_mul, conj_hop, Complex.conj_ofReal]

lemma switched_swept (cϑ : Continuous ϑ) : Lasers.Switched fun s i j => (swept energy rung P s₀ g φ ϑ).strength i j s := by
  have h1 : Lasers.Switched ϑ := fun s => ⟨⟨1, one_pos, ϑ, cϑ, fun _ _ => rfl⟩, 1, one_pos, ϑ, cϑ, fun _ _ => rfl⟩
  have h2 := Lasers.switched_cut (p := fun s => P.strength (s - s₀) / 2) ((P.cont.comp (by fun_prop)).div_const 2) s₀ (s₀ + P.duration)
  have cph : Continuous ph := by unfold ph; fun_prop
  refine (h1.prodMk h2).map (u := fun x : ℝ × ℝ => fun i j => hop (φ + x.1) (rungs rung i) (rungs rung j) * (x.2 : ℂ)) ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold hop
  split_ifs <;> fun_prop

/-- How fast a wander changes the strengths. -/
lemma sum_swept_le [Fintype ρ] (hr : Function.Injective (rungs rung)) (j : Fin 2 ⊕ ρ) (s : ℝ) :
    ∑ i, ‖(swept energy rung P s₀ g φ ϑ).strength i j s - (ladder energy rung P s₀ g φ).strength i j s‖ ≤ if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) * |ϑ s| else 0 := by
  simp only [swept, ladder, ← sub_mul, norm_mul, ← Finset.sum_mul]
  split_ifs with h
  · have h1 := sum_hop_sub_le hr φ (ϑ s) (rungs rung j)
    have h3 := P.nonneg (s - s₀)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc _ ≤ 2 * |ϑ s| * (P.strength (s - s₀) / 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = _ := by ring
  · simp

lemma swept_symm (i j : Fin 2 ⊕ ρ) (s : ℝ) : ‖(swept energy rung P s₀ g φ ϑ).strength i j s - (ladder energy rung P s₀ g φ).strength i j s‖ =
    ‖(swept energy rung P s₀ g φ ϑ).strength j i s - (ladder energy rung P s₀ g φ).strength j i s‖ := by
  simp only [swept, ladder, ← sub_mul, norm_mul, norm_hop_symm φ (ϑ s) (rungs rung i)]

end Swept

/-- **The area of a pulse times the wander**, `∫ Ω|ϑ|`, for a pulse that starts at the time `s₀`. -/
noncomputable def wanderArea (P : PulseShape) (s₀ : ℝ) (ϑ : ℝ → ℝ) : ℝ := ∫ s in s₀..s₀ + P.duration, P.strength (s - s₀) * |ϑ s|

section Area

variable {P : PulseShape} {s₀ : ℝ} {ϑ : ℝ → ℝ}

lemma continuous_wander (cϑ : Continuous ϑ) : Continuous fun s => P.strength (s - s₀) * |ϑ s| := (P.cont.comp (by fun_prop)).mul cϑ.abs

/-- The part of the area up to each time. -/
lemma exists_partial_area (cϑ : Continuous ϑ) : ∃ H : ℝ → ℝ, Continuous H ∧ (∀ s, HasDerivWithinAt H (if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) * |ϑ s| else 0) (Ici s) s) ∧
    ∀ u₀ u₁, H u₁ - H u₀ ≤ wanderArea P s₀ ϑ := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s => P.strength (s - s₀) * |ϑ s| := ⟨_, rfl⟩
  have cf : Continuous f := by rw [hf]; exact continuous_wander cϑ
  have f0 : ∀ s, 0 ≤ f s := fun s => by rw [hf]; exact mul_nonneg (P.nonneg _) (abs_nonneg _)
  have dF : ∀ x, HasDerivAt (fun x => ∫ s in s₀..x, f s) (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _) (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  have cF : Continuous fun x => ∫ s in s₀..x, f s := continuous_iff_continuousAt.2 fun x => (dF x).continuousAt
  have cT : Continuous (pulseTime P s₀) := by unfold pulseTime; fun_prop
  refine ⟨fun s => ∫ x in s₀..s₀ + pulseTime P s₀ s, f x, cF.comp (continuous_const.add cT), fun s => ?_, fun u₀ u₁ => ?_⟩
  · refine ((dF (s₀ + pulseTime P s₀ s)).comp_hasDerivWithinAt s ((hasDerivWithinAt_pulseTime P s₀ s).const_add s₀)).congr_deriv ?_
    split_ifs with h
    · have e : s₀ + pulseTime P s₀ s = s := by rw [pulseTime, min_eq_left (by linarith [h.2]), max_eq_right (by linarith [h.1])]; ring
      rw [e, mul_one, hf]
    · rw [mul_zero]
  · have m1 := pulseTime_mem P s₀ u₁
    have m0 := pulseTime_mem P s₀ u₀
    have h0 : 0 ≤ ∫ x in s₀..s₀ + pulseTime P s₀ u₀, f x := intervalIntegral.integral_nonneg (by linarith [m0.1]) fun x _ => f0 x
    have h1 : ∫ x in s₀..s₀ + pulseTime P s₀ u₁, f x ≤ ∫ x in s₀..s₀ + P.duration, f x :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith [m1.1]) (by linarith [m1.2]) (ae_of_all _ f0) (cf.intervalIntegrable _ _)
    rw [wanderArea, ← hf]
    linarith

/-- A wander that is at most `u` at each time. -/
lemma wanderArea_le {m m' : ℝ} (hP : Gentle P m m') (cϑ : Continuous ϑ) {u : ℝ → ℝ} (cu : Continuous u) (h : ∀ s ∈ Icc s₀ (s₀ + P.duration), |ϑ s| ≤ u s) :
    wanderArea P s₀ ϑ ≤ m * ∫ s in s₀..s₀ + P.duration, u s := by
  rw [wanderArea, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith [P.duration_nonneg]) ((continuous_wander cϑ).intervalIntegrable _ _) ((cu.const_mul m).intervalIntegrable _ _) fun s hs => ?_
  exact mul_le_mul (hP.le (s - s₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩) (h s hs) (abs_nonneg _) ((P.nonneg (s - s₀)).trans (hP.le (s - s₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩))

/-- **A wander of at most `θ`** has at most the area `θ` times that of the pulse. -/
lemma wanderArea_le_const {m m' θ : ℝ} (hP : Gentle P m m') (cϑ : Continuous ϑ) (h : ∀ s ∈ Icc s₀ (s₀ + P.duration), |ϑ s| ≤ θ) : wanderArea P s₀ ϑ ≤ m * P.duration * θ :=
  (wanderArea_le hP cϑ continuous_const h).trans_eq (by simp; ring)

end Area

/-! ## C. A laser frequency that is off -/

section Frequency

variable {ν : ℝ → ℝ}

/-- **The phase of a laser whose frequency is off by `ν`**, counted from its phase at the time `c`. -/
noncomputable def driftPhase (ν : ℝ → ℝ) (c s : ℝ) : ℝ := ∫ x in c..s, ν x

lemma hasDerivAt_driftPhase (cν : Continuous ν) (c s : ℝ) : HasDerivAt (driftPhase ν c) (ν s) s :=
  intervalIntegral.integral_hasDerivAt_right (cν.intervalIntegrable _ _) (cν.stronglyMeasurableAtFilter _ _) cν.continuousAt

lemma continuous_driftPhase (cν : Continuous ν) (c : ℝ) : Continuous (driftPhase ν c) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_driftPhase cν c s).continuousAt

/-- The time from the middle of a pulse, on average. -/
lemma integral_abs_middle (s₀ : ℝ) {d : ℝ} (hd : 0 ≤ d) : ∫ s in s₀..s₀ + d, |s - (s₀ + d / 2)| = d ^ 2 / 4 := by
  have c : Continuous fun s : ℝ => |s - (s₀ + d / 2)| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable s₀ (s₀ + d / 2)) (c.intervalIntegrable (s₀ + d / 2) (s₀ + d))]
  have e1 : ∫ s in s₀..s₀ + d / 2, |s - (s₀ + d / 2)| = ∫ s in s₀..s₀ + d / 2, ((s₀ + d / 2) - s) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      rw [abs_of_nonpos (by linarith [hs.2])]; ring
  have e2 : ∫ s in s₀ + d / 2..s₀ + d, |s - (s₀ + d / 2)| = ∫ s in s₀ + d / 2..s₀ + d, (s - (s₀ + d / 2)) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      rw [abs_of_nonneg (by linarith [hs.1])]
  rw [e1, e2, intervalIntegral.integral_comp_sub_left (fun x => x), intervalIntegral.integral_comp_sub_right (fun x => x), integral_id, integral_id]
  ring

/-- **A frequency that is off by at most `N`** during a pulse that has the right phase in its middle: the area with the wander is at most `N d/4` times that of the pulse. -/
lemma wanderArea_drift_le {P : PulseShape} {m m' N s₀ : ℝ} (hP : Gentle P m m') (cν : Continuous ν) (hν : ∀ s ∈ Icc s₀ (s₀ + P.duration), |ν s| ≤ N) :
    wanderArea P s₀ (driftPhase ν (s₀ + P.duration / 2)) ≤ m * P.duration * (N * P.duration / 4) := by
  have d0 := P.duration_nonneg
  have mid : s₀ + P.duration / 2 ∈ Icc s₀ (s₀ + P.duration) := ⟨by linarith, by linarith⟩
  refine (wanderArea_le hP (continuous_driftPhase cν _) (u := fun s => N * |s - (s₀ + P.duration / 2)|) (by fun_prop) fun s hs => ?_).trans_eq ?_
  · exact intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀ + P.duration / 2) (b := s) (f := ν) (C := N) fun x hx => hν x (uIcc_subset_Icc mid hs (uIoc_subset_uIcc hx))
  · rw [intervalIntegral.integral_const_mul, integral_abs_middle s₀ d0]; ring

/-- The wander of a linear sweep by `r` per unit of time that has the right frequency and phase at the time `c`. -/
lemma driftPhase_sweep (r c s : ℝ) : driftPhase (fun x => r * (x - c)) c s = r * (s - c) ^ 2 / 2 := by
  rw [driftPhase, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]; ring

/-- **A linear sweep** by `r` per unit of time through the right frequency in the middle of the pulse: the area with the wander is at most `|r| d²/24` times that of the pulse. -/
lemma wanderArea_sweep_le {P : PulseShape} {m m' s₀ : ℝ} (hP : Gentle P m m') (r : ℝ) :
    wanderArea P s₀ (driftPhase (fun x => r * (x - (s₀ + P.duration / 2))) (s₀ + P.duration / 2)) ≤ m * P.duration * (|r| * P.duration ^ 2 / 24) := by
  refine (wanderArea_le hP (continuous_driftPhase (by fun_prop) _) (u := fun s => |r| / 2 * (s - (s₀ + P.duration / 2)) ^ 2) (by fun_prop) fun s _ => le_of_eq ?_).trans_eq ?_
  · rw [driftPhase_sweep, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (s - (s₀ + P.duration / 2))), abs_two]; ring
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]; norm_num; ring

end Frequency

end PhyslibColdAtoms.Scattering
