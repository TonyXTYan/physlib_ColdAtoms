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
* `sum_swept_le` : a wander of at most `θ` changes the strengths at each rung by at most the part `θ`.
* `driftPhase`, `abs_driftPhase_le` : a frequency that is off by at most `N` during a pulse of duration `d` takes the phase at most `N d/2` from its value in the middle of the pulse.
* `abs_sweep_le` : for a linear sweep at the rate `r` it is at most `|r| d²/8`.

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

/-- A sum over the ways into each state, in the mean square. -/
lemma sqrt_sum_sq_le {c : ι → ι → ℝ} (c0 : ∀ i j, 0 ≤ c i j) {C : ℝ} (row : ∀ i, ∑ j, c i j ≤ C) (col : ∀ j, ∑ i, c i j ≤ C) (C0 : 0 ≤ C) (x : ι → ℝ) :
    Real.sqrt (∑ i, (∑ j, c i j * x j) ^ 2) ≤ C * Real.sqrt (∑ j, x j ^ 2) := by
  rw [← Real.sqrt_sq C0, ← Real.sqrt_mul (sq_nonneg C)]
  refine Real.sqrt_le_sqrt ?_
  have one : ∀ i, (∑ j, c i j * x j) ^ 2 ≤ C * ∑ j, c i j * x j ^ 2 := fun i => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (c i j)) fun j => Real.sqrt (c i j) * x j
    have e1 : ∀ j, Real.sqrt (c i j) * (Real.sqrt (c i j) * x j) = c i j * x j := fun j => by rw [← mul_assoc, Real.mul_self_sqrt (c0 i j)]
    have e2 : ∀ j, Real.sqrt (c i j) ^ 2 = c i j := fun j => Real.sq_sqrt (c0 i j)
    simp only [e1, mul_pow, e2] at h
    exact h.trans (mul_le_mul_of_nonneg_right (row i) (Finset.sum_nonneg fun j _ => mul_nonneg (c0 i j) (sq_nonneg _)))
  calc _ ≤ ∑ i, C * ∑ j, c i j * x j ^ 2 := Finset.sum_le_sum fun i _ => one i
    _ = C * ∑ j, (∑ i, c i j) * x j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ C * ∑ j, C * x j ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)) C0
    _ = _ := by rw [← Finset.mul_sum]; ring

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
  have k := sizeOf₂_le_of_sizeOf₂ (d := fun s => a s - a' s) (e := fun s => L.push T s (a' s) - L'.push T s (a' s)) (T := T) (H := fun s => B * H s * sizeOf₂ (a' s₀))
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

/-- How much a wander of at most `θ` changes the strengths. -/
lemma sum_swept_le [Fintype ρ] (hr : Function.Injective (rungs rung)) {m m' θ : ℝ} (hP : Gentle P m m') (hϑ : ∀ s ∈ Ico s₀ (s₀ + P.duration), |ϑ s| ≤ θ) (j : Fin 2 ⊕ ρ) (s : ℝ) :
    ∑ i, ‖(swept energy rung P s₀ g φ ϑ).strength i j s - (ladder energy rung P s₀ g φ).strength i j s‖ ≤ θ * (m * if s ∈ Ico s₀ (s₀ + P.duration) then 1 else 0) := by
  simp only [swept, ladder, ← sub_mul, norm_mul, ← Finset.sum_mul]
  split_ifs with h
  · have h1 := sum_hop_sub_le hr φ (ϑ s) (rungs rung j)
    have h2 := hP.le (s - s₀) ⟨by linarith [h.1], by linarith [h.2]⟩
    have h3 := P.nonneg (s - s₀)
    have h4 := hϑ s h
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc _ ≤ 2 * |ϑ s| * (P.strength (s - s₀) / 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = |ϑ s| * P.strength (s - s₀) := by ring
      _ ≤ θ * m := mul_le_mul h4 h2 h3 ((abs_nonneg _).trans h4)
      _ = _ := by ring
  · simp

lemma swept_symm (i j : Fin 2 ⊕ ρ) (s : ℝ) : ‖(swept energy rung P s₀ g φ ϑ).strength i j s - (ladder energy rung P s₀ g φ).strength i j s‖ =
    ‖(swept energy rung P s₀ g φ ϑ).strength j i s - (ladder energy rung P s₀ g φ).strength j i s‖ := by
  simp only [swept, ladder, ← sub_mul, norm_mul, norm_hop_symm φ (ϑ s) (rungs rung i)]

end Swept

/-! ## C. A laser frequency that is off -/

section Frequency

variable {ν : ℝ → ℝ}

/-- **The phase of a laser whose frequency is off by `ν`**, counted from its phase at the time `c`. -/
noncomputable def driftPhase (ν : ℝ → ℝ) (c s : ℝ) : ℝ := ∫ x in c..s, ν x

lemma hasDerivAt_driftPhase (cν : Continuous ν) (c s : ℝ) : HasDerivAt (driftPhase ν c) (ν s) s :=
  intervalIntegral.integral_hasDerivAt_right (cν.intervalIntegrable _ _) (cν.stronglyMeasurableAtFilter _ _) cν.continuousAt

lemma continuous_driftPhase (cν : Continuous ν) (c : ℝ) : Continuous (driftPhase ν c) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_driftPhase cν c s).continuousAt

/-- **A frequency that is off by at most `N` during a pulse of duration `d`** takes the phase at most `N d/2` from its value in the middle of the pulse. -/
lemma abs_driftPhase_le {s₀ d N : ℝ} (hν : ∀ s ∈ Icc s₀ (s₀ + d), |ν s| ≤ N) {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + d)) : |driftPhase ν (s₀ + d / 2) s| ≤ N * (d / 2) := by
  have d0 : 0 ≤ d := by linarith [hs.1, hs.2]
  have N0 : 0 ≤ N := (abs_nonneg _).trans (hν s hs)
  have m : s₀ + d / 2 ∈ Icc s₀ (s₀ + d) := ⟨by linarith, by linarith⟩
  have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀ + d / 2) (b := s) (f := ν) (C := N) fun x hx => hν x (uIcc_subset_Icc m hs (uIoc_subset_uIcc hx))
  refine k.trans (mul_le_mul_of_nonneg_left ?_ N0)
  rw [abs_le]; constructor <;> linarith [hs.1, hs.2]

/-- **A linear sweep** by `r` per unit of time that has the right frequency in the middle of the pulse takes the phase at most `|r| d²/8` away. -/
lemma abs_sweep_le {s₀ d : ℝ} (r : ℝ) {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + d)) :
    driftPhase (fun x => r * (x - (s₀ + d / 2))) (s₀ + d / 2) s = r * (s - (s₀ + d / 2)) ^ 2 / 2 ∧ |driftPhase (fun x => r * (x - (s₀ + d / 2))) (s₀ + d / 2) s| ≤ |r| * d ^ 2 / 8 := by
  have e : driftPhase (fun x => r * (x - (s₀ + d / 2))) (s₀ + d / 2) s = r * (s - (s₀ + d / 2)) ^ 2 / 2 := by
    rw [driftPhase, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]; ring
  refine ⟨e, ?_⟩
  rw [e, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (s - (s₀ + d / 2))), abs_two]
  have : (s - (s₀ + d / 2)) ^ 2 ≤ (d / 2) ^ 2 := sq_le_sq' (by linarith [hs.1]) (by linarith [hs.2])
  have := mul_le_mul_of_nonneg_left this (abs_nonneg r)
  linarith

end Frequency

end PhyslibColdAtoms.Scattering
