/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DerivedTrials
import PhyslibColdAtoms.Scattering.ForcedBell

/-!
# Several pairs in a trial, for any lasers that are near ideal and with a force between the atoms

## Overview

`DerivedTrials` gets `S` from the mean counts of whole trials, for pulses that couple the momentum states of the atoms directly. This file does so for any lasers that are near ideal, like the beams of light of `LightAtom`, and with a force between the
atoms of a pair at all times. The detectors see a label of each atom, the rung on which it seems to be. Atoms in other states may have any labels, also those of the two states that count.

## Key results

* `seen` : the counts of an outcome when the detectors only see the labels, `pairLaw_seen` : the chance of an outcome.
* `AtomLasers.keepsWindows` : after long flights the pulses keep the offsets of the atoms.
* `AtomLasers.eventually_seen_near` : the atoms that aren't selected add nothing to the counts.
* `AtomLasers.eventually_trials` : **`S` from whole trials with several pairs.**

## Hypotheses

Those of `ForcedBell`, beams with uniformly continuous profiles, and pairs that are independent of each other, with no force between atoms of different pairs. All pairs meet the same lasers.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]

/-! ## A. What the detectors see -/

/-- **The counts of the outcome `i`, `j` when the detectors see the labels of the atoms**, with the offsets in `D`. The two states of each atom have the labels `0` and `1`, and `r₁`, `r₂` are those of the other states. -/
noncomputable def seen (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (D : Set (Both Space3 Space3)) (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (i j : Fin 2) : ℝ :=
  ∑ s, if rungs r₁ s.1 = (i : ℤ) ∧ rungs r₂ s.2 = (j : ℤ) then countIn D (b s) else 0

variable (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) {D : Set (Both Space3 Space3)}

lemma seen_nonneg (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (i j : Fin 2) : 0 ≤ seen r₁ r₂ D b i j :=
  Finset.sum_nonneg fun s _ => by split_ifs; exacts [countIn_nonneg _ _, le_rfl]

/-- **The chance of an outcome** is what the detectors see of the pair in this outcome over its size. -/
theorem pairLaw_seen {b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hb : 0 < sizeOf₂ b) {E : Set (Space3 × Space3)} (mE : MeasurableSet E) (i j : Fin 2) :
    pairLaw r₁ r₂ b (rungSet E i j) = ENNReal.ofReal (seen r₁ r₂ (bothIn E) b i j / sizeOf₂ b ^ 2) := by
  have one : ∀ k, ((volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b k κ‖ ^ 2)).map (place₂ r₁ r₂ k) (rungSet E i j) =
      ENNReal.ofReal (if rungs r₁ k.1 = (i : ℤ) ∧ rungs r₂ k.2 = (j : ℤ) then countIn (bothIn E) (b k) else 0) := fun k => by
    rw [Measure.map_apply (measurable_place₂ r₁ r₂ k) (measurableSet_rungSet mE i j)]
    split_ifs with h
    · have e : place₂ r₁ r₂ k ⁻¹' rungSet E i j = bothIn E := by
        ext κ; simp [place₂, rungSet, bothIn, h.1, h.2]
      rw [e, withDensity_apply _ (measurableSet_bothIn mE), lintegral_packet]
    · have e : place₂ r₁ r₂ k ⁻¹' rungSet E i j = ∅ := by
        ext κ
        simp only [place₂, rungSet, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun a => h ⟨a.1, a.2.1⟩
      rw [e, measure_empty, ENNReal.ofReal_zero]
  rw [pairLaw, _root_.smul_apply, _root_.sum_apply, Finset.sum_congr rfl fun j _ => one j, ← ENNReal.ofReal_sum_of_nonneg fun s _ => by split_ifs; exacts [countIn_nonneg _ _, le_rfl], smul_eq_mul,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  rfl

lemma rungs_inl {ρ : Type} (r : ρ → ℤ) (i : Fin 2) : rungs r (.inl i) = (i : ℤ) := by fin_cases i <;> rfl

/-- The detectors see at least the pairs in the two states of each atom. -/
lemma count_le_seen (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (i j : Fin 2) : countIn D (b (rung₂ (i, j))) ≤ seen r₁ r₂ D b i j := by
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun s => if rungs r₁ s.1 = (i : ℤ) ∧ rungs r₂ s.2 = (j : ℤ) then countIn D (b s) else 0) (fun s _ => by split_ifs; exacts [countIn_nonneg _ _, le_rfl]) (Finset.mem_univ (rung₂ (i, j))))
  rw [ite_eq_left ⟨rungs_inl r₁ i, rungs_inl r₂ j⟩]

/-- Each pair is seen in one outcome at most. -/
lemma sum_labels_le (x y : ℤ) {c : ℝ} (hc : 0 ≤ c) : ∑ i : Fin 2, ∑ j : Fin 2, (if x = (i : ℤ) ∧ y = (j : ℤ) then c else 0) ≤ c := by
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  split_ifs <;> first | omega | linarith

lemma sum_seen_le (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : ∑ i, ∑ j, seen r₁ r₂ D b i j ≤ ∑ s, countIn D (b s) := by
  simp only [seen]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_le_sum fun s _ => sum_labels_le _ _ (countIn_nonneg _ _)

/-- **What the detectors see beyond the two states of each atom are pairs in other states.** -/
lemma total_seen_sub_le [DecidableEq ρ₁] [DecidableEq ρ₂] (mD : MeasurableSet D) (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : total (fun i j => seen r₁ r₂ D b i j - countIn D (b (rung₂ (i, j)))) ≤ otherPairs b := by
  have a := sum_seen_le r₁ r₂ (D := D) b
  have c := sum_rung₂_le (g := fun s => ‖b s‖ ^ 2 - countIn D (b s)) fun s => by
    have := countIn_compl mD (b s); have := countIn_nonneg Dᶜ (b s); linarith
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at c
  have e1 : total (fun i j => seen r₁ r₂ D b i j - countIn D (b (rung₂ (i, j)))) = ∑ i, ∑ j, seen r₁ r₂ D b i j - ∑ i, countIn D (b (rung₂ i)) := by
    rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, total]; ring
  rw [e1, otherPairs, sizeOf₂_sq]
  linarith

/-- What the detectors see changes by at most the change of all counts. -/
lemma abs_seen_sub_le (b b' : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (i j : Fin 2) : |seen r₁ r₂ D b i j - seen r₁ r₂ D b' i j| ≤ ∑ s, |countIn D (b s) - countIn D (b' s)| := by
  rw [seen, seen, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  split_ifs
  · exact le_rfl
  · rw [sub_zero, abs_zero]; exact abs_nonneg _

/-! ## B. The atoms that aren't selected -/

/-- Flights that end close to flights that keep the windows keep them too. -/
lemma KeepsWindows.of_close {ι : Type*} [Fintype ι] {start y y' : ℕ → ι → Packet (Both Space3 Space3)} (h : KeepsWindows start fun n z => z = y' n) (near : Tendsto (fun n => sizeOf₂ (y n - y' n)) atTop (𝓝 0)) :
    KeepsWindows start fun n z => z = y n := fun h' wh ε hε => by
  obtain ⟨C, hC⟩ := wh.tame.bdd
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  filter_upwards [h h' wh _ (half_pos hε), near.eventually (gt_mem_nhds (show 0 < ε / (2 * (C + 1)) by positivity))] with n k1 k2 z hz
  have k1 := k1 _ rfl
  have e : (fun i => mult h' (z i)) = (fun i => mult h' (y' n i)) + fun i => mult h' ((y n - y' n) i) := by
    funext i; rw [hz, Pi.add_apply, ← map_add, Pi.sub_apply, add_sub_cancel]
  have k3 : sizeOf₂ (fun i => mult h' ((y n - y' n) i)) ≤ C * sizeOf₂ (y n - y' n) := by
    rw [sizeOf₂, sizeOf₂, ← Real.sqrt_sq C0, ← Real.sqrt_mul (sq_nonneg C), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_mult_le wh.tame.meas hC _) 2
  have k4 : C * sizeOf₂ (y n - y' n) ≤ ε / 2 := by
    calc _ ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul (by linarith) k2.le (sizeOf₂_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  rw [e]
  linarith [sizeOf₂_add_le (fun i => mult h' (y' n i)) fun i => mult h' ((y n - y' n) i)]

section Flights

variable [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {C₁ C₂ : Type} {B₁ B₂ : ℝ} {k₁ : AtomLasers A₁ ρ₁ C₁ B₁} {k₂ : AtomLasers A₂ ρ₂ C₂ B₂} {c₁ : C₁} {c₂ : C₂} {σ ρ₀ ρ' : ℝ}

/-- The beams of the lasers `c` have uniformly continuous profiles. -/
structure AtomLasers.Uniform {A : FlyingAtom} {ρ C : Type} [Fintype ρ] {B : ℝ} (k : AtomLasers A ρ C B) (c : C) : Prop where
  mirror : ∀ i j, UniformContinuous ((k.mirror c).profile i j)
  split : ∀ φ i j, UniformContinuous ((k.split c φ).profile i j)

/-- **After long flights the pulses keep the offsets of the atoms.** -/
theorem AtomLasers.keepsWindows (u₁ : k₁.Uniform c₁) (u₂ : k₂.Uniform c₂) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (φ₁ φ₂ : ℝ) {start : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {N : ℝ} (N0 : 0 < N)
    (hN : ∀ᶠ n in atTop, sizeOf₂ (start n) ≤ N) :
    KeepsWindows start fun n y => ∃ a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ a b ∧ a 0 = start n ∧ b ρ' = y := by
  obtain ⟨M, m₁, n₁⟩ := k₁.one c₁ φ₁
  obtain ⟨M', m₂, n₂⟩ := k₂.one c₂ φ₂
  have S := sound_pair m₁ m₂
  have S' := sound_pair n₁ n₂
  refine KeepsWindows.of_flights (fun {h} wh {ε} hε => ?_) N0 hN
  have w1 := ht.eventually (Lasers.Moves.window_le wh (uniform_pair_profile u₁.mirror u₂.mirror) S.nonneg S.regular.profile_le hσ (half_pos hε))
  have w2 := (ht.const_mul_atTop two_pos).eventually (Lasers.Moves.window_le wh (uniform_pair_profile (u₁.split φ₁) (u₂.split φ₂)) S'.nonneg S'.regular.profile_le hρ (half_pos hε))
  filter_upwards [w1, w2] with n q1 q2 y hy
  obtain ⟨a, b, fly, a0, rfl⟩ := hy
  rw [← a0]
  exact window_two_le wh.tame (fun j => ((S.regular.energy j).measurable.const_mul (t n)).neg) hε.le (q1 _ rfl S.regular S.hermitian a fly.mirror) (q2 _ rfl S'.regular S'.hermitian b fly.split)
    (fly.mirror.sizeOf₂_le S.regular S.hermitian ⟨hσ, le_rfl⟩) fly.flight

end Flights

/-- **Two pairs whose difference has few counts in `D` have close counts there.** -/
lemma sum_abs_countIn_sub_le {ι : Type*} [Fintype ι] (mD : MeasurableSet D) (x y : ι → Packet (Both Space3 Space3)) {e : ℝ} (e0 : 0 ≤ e) (h : ∑ j, countIn D ((x - y) j) ≤ e ^ 2) :
    ∑ j, |countIn D (x j) - countIn D (y j)| ≤ e * (e + 2 * sizeOf₂ y) := by
  obtain ⟨P, hP⟩ : ∃ P : Packet (Both Space3 Space3) →L[ℂ] Packet (Both Space3 Space3), P = mult (D.indicator fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have eP : ∀ g, countIn D g = ‖P g‖ ^ 2 := fun g => by rw [hP, countIn_eq mD]
  have eq : ∀ g : Packet (Both Space3 Space3), countIn univ g = ‖g‖ ^ 2 := fun g => by rw [countIn, setIntegral_univ, norm_sq_packet]
  have a := sum_abs_sq_sub_le (D := univ) MeasurableSet.univ (fun j => P (x j)) fun j => P (y j)
  simp only [eq, ← eP] at a
  have s1 : sizeOf₂ ((fun j => P (x j)) - fun j => P (y j)) ≤ e := by
    refine (sq_le_sq₀ (sizeOf₂_nonneg _) e0).1 (le_trans (le_of_eq ?_) h)
    rw [sizeOf₂_sq]
    exact Finset.sum_congr rfl fun j _ => by rw [eP, Pi.sub_apply, Pi.sub_apply, map_sub]
  have s2 : sizeOf₂ (fun j => P (y j)) ≤ sizeOf₂ y := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    rw [← eP, norm_sq_packet]
    exact setIntegral_le_integral (integrable_norm_sq_packet _) (ae_of_all _ fun _ => sq_nonneg _)
  refine a.trans ?_
  have := sizeOf₂_nonneg ((fun j => P (x j)) - fun j => P (y j))
  have := sizeOf₂_nonneg fun j => P (y j)
  gcongr

/-- The counts of a sum of two parts. -/
lemma sum_countIn_add_le {ι : Type*} [Fintype ι] (mD : MeasurableSet D) (x y : ι → Packet (Both Space3 Space3)) {e e' : ℝ} (e0 : 0 ≤ e) (hx : ∑ j, countIn D (x j) ≤ e ^ 2) (hy : sizeOf₂ y ≤ e') : ∑ j, countIn D ((x + y) j) ≤ (e + e') ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P : Packet (Both Space3 Space3) →L[ℂ] Packet (Both Space3 Space3), P = mult (D.indicator fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have eP : ∀ g, countIn D g = ‖P g‖ ^ 2 := fun g => by rw [hP, countIn_eq mD]
  have s2 : sizeOf₂ (fun j => P (y j)) ≤ sizeOf₂ y := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    rw [← eP, norm_sq_packet]
    exact setIntegral_le_integral (integrable_norm_sq_packet _) (ae_of_all _ fun _ => sq_nonneg _)
  have s1 : sizeOf₂ (fun j => P (x j)) ≤ e := by
    refine (sq_le_sq₀ (sizeOf₂_nonneg _) e0).1 (le_trans (le_of_eq ?_) hx)
    rw [sizeOf₂_sq]
    exact Finset.sum_congr rfl fun j _ => (eP _).symm
  have s3 := sizeOf₂_add_le (fun j => P (x j)) fun j => P (y j)
  have e1 : ∑ j, countIn D ((x + y) j) = sizeOf₂ ((fun j => P (x j)) + fun j => P (y j)) ^ 2 := by
    rw [sizeOf₂_sq]
    exact Finset.sum_congr rfl fun j _ => by rw [eP, Pi.add_apply, Pi.add_apply, map_add]
  rw [e1]
  exact pow_le_pow_left₀ (sizeOf₂_nonneg _) (by linarith) 2

lemma KeepsWindows.mono {ι : Type*} [Fintype ι] {start : ℕ → ι → Packet (Both Space3 Space3)} {P P' : ℕ → (ι → Packet (Both Space3 Space3)) → Prop} (h : KeepsWindows start P) (le : ∀ n y, P' n y → P n y) : KeepsWindows start P' :=
  fun h' wh ε hε => (h h' wh ε hε).mono fun n k y hy => k y (le n y hy)

section Flights

variable [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {C₁ C₂ : Type} {B₁ B₂ : ℝ} {k₁ : AtomLasers A₁ ρ₁ C₁ B₁} {k₂ : AtomLasers A₂ ρ₂ C₂ B₂} {c₁ : C₁} {c₂ : C₂} {σ ρ₀ ρ' : ℝ} {r₁ r₂}

/-! ## C. The whole pair with the force -/

/-- **How the pairs start.** The whole pair is `χ n` at the start of the pulses, in the two states of each atom. It settles to `h`, long after the collision. Its selected part is `ψ n`, which settles to `f` with offsets in `bothIn E`, and the
rest settles outside the closed set `bothIn k`. -/
structure PairStart (A₁ A₂ : FlyingAtom) (t : ℕ → ℝ) (E k : Set (Space3 × Space3)) (χ ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3))
    (h f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Prop where
  long : Tendsto t atTop atTop
  measurable : MeasurableSet E
  compact : IsCompact k
  sub : E ⊆ k
  parts : ∀ n, extend (χ n) = extend (ψ n) + rest n
  ends : extend f + R = extend h
  whole : Tendsto (fun n => ‖χ n - freeStart A₁ A₂ (t n) h‖) atTop (𝓝 0)
  selected : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)
  inside : ∀ i, ∀ᵐ κ, κ ∉ bothIn E → f i κ = 0
  some : 0 < sizeOf₂ f
  settles : Settles rest R (bothIn k)

variable {t : ℕ → ℝ} {E k : Set (Space3 × Space3)} {χ ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
  {h f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (P : PairStart A₁ A₂ t E k χ ψ rest h f R)
  (W : PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁) (kin₁ : ∀ i, FlyingAtom.Kinetic₁ α₁ (k₁.energy i)) (kin₂ : ∀ i, FlyingAtom.Kinetic₁ α₂ (k₂.energy i)) (u₁ : k₁.Uniform c₁) (u₂ : k₂.Uniform c₂) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ')
include P a0 kin₁ kin₂ u₁ u₂ hσ hρ

/-- **The atoms that aren't selected add nothing to the counts** after long flights, also when a force acts between the atoms. `b'` is the end of the selected part alone without the force, and `b` that of the whole pair with it. -/
theorem AtomLasers.eventually_seen_near {φ₁ φ₂ : ℝ} {a' b' a c b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (plain : ∀ n, k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a' n) (b' n))
    (forced : ∀ n, k₁.ForcedFlight k₂ W c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n)) (h' : ∀ n, a' n 0 = extend (ψ n)) (begins : ∀ n, a n 0 = extend (χ n)) {x : ℝ} (x0 : 0 < x) :
    ∀ᶠ n in atTop, ∀ i j, |seen r₁ r₂ (bothIn E) (b n ρ') i j - seen r₁ r₂ (bothIn E) (b' n ρ') i j| ≤ x := by
  obtain ⟨M, m₁, n₁⟩ := k₁.one c₁ φ₁
  obtain ⟨M', m₂, n₂⟩ := k₂.one c₂ φ₂
  have mD := measurableSet_bothIn P.measurable
  choose a₀ b₀ fly₀ first₀ using fun n => k₁.exists_flight k₂ c₁ c₂ (t n) hσ hρ φ₁ φ₂ (extend (χ n))
  have near := AtomLasers.tendsto_forced_flight W a0 kin₁ kin₂ hσ hρ P.long P.whole fly₀ forced first₀ begins
  obtain ⟨F, hF⟩ : ∃ F, F = sizeOf₂ f + 1 := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; linarith [sizeOf₂_nonneg f]
  obtain ⟨e, he⟩ : ∃ e, e = min 1 (x / (1 + 2 * F)) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 := by rw [he]; exact min_le_left _ _
  have e2 : e * (1 + 2 * F) ≤ x := by rw [← le_div_iff₀ (by positivity), he]; exact min_le_right _ _
  obtain ⟨θ, mθ, hθ⟩ := P.settles.phases
  have keep := AtomLasers.keepsWindows (k₁ := k₁) (k₂ := k₂) u₁ u₂ hσ hρ P.long φ₁ φ₂ (by linarith [sizeOf₂_nonneg R]) (eventually_size_le mθ hθ)
  have out := keep.rest_out (D := bothIn E) (k := bothIn k) (isCompact_bothIn P.compact) (fun _ h => P.sub h) mD P.settles.outside mθ hθ (half_pos e0)
  have size := tendsto_sizeOf₂ P.selected fun n => sizeOf₂_freeStart (t n) f
  filter_upwards [near.eventually (gt_mem_nhds (half_pos e0)), out, size.eventually (gt_mem_nhds (lt_add_one _))] with n q1 q2 q3 i j
  have q2 := q2 (b₀ n ρ' - b' n ρ') ⟨_, _, (fly₀ n).sub (plain n), by rw [Pi.sub_apply, first₀, h', P.parts, add_sub_cancel_left], rfl⟩
  have d : b n ρ' - b' n ρ' = (b₀ n ρ' - b' n ρ') + (b n ρ' - b₀ n ρ') := by abel
  have q4 := sum_countIn_add_le mD (b₀ n ρ' - b' n ρ') (b n ρ' - b₀ n ρ') (half_pos e0).le q2 q1.le
  rw [← d, add_halves] at q4
  have s1 : sizeOf₂ (b' n ρ') ≤ F := by
    rw [(plain n).size_eq m₁ n₁ m₂ n₂ hσ hρ, h', sizeOf₂_extend, hF]; exact q3.le
  refine (abs_seen_sub_le r₁ r₂ _ _ i j).trans ((sum_abs_countIn_sub_le mD _ _ e0.le q4).trans (le_trans ?_ e2))
  gcongr

/-- **The pulses and the force don't make the accidental coincidences more**, up to as little as we like after long flights. -/
theorem AtomLasers.eventually_accidental {φ₁ φ₂ : ℝ} {a c b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (forced : ∀ n, k₁.ForcedFlight k₂ W c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n))
    (begins : ∀ n, a n 0 = extend (χ n)) {e : ℝ} (e0 : 0 < e) :
    ∀ᶠ n in atTop, accidental (b n ρ') k ≤ accidental (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) h) k + e := by
  choose a₀ b₀ fly₀ first₀ using fun n => k₁.exists_flight k₂ c₁ c₂ (t n) hσ hρ φ₁ φ₂ (extend (χ n))
  have near := AtomLasers.tendsto_forced_flight W a0 kin₁ kin₂ hσ hρ P.long P.whole fly₀ forced first₀ begins
  obtain ⟨θ, mθ, hθ⟩ := P.settles.phases
  obtain ⟨θ', mθ', hθ'⟩ := exists_whole_phases (A₁ := A₁) (A₂ := A₂) (measurableSet_bothIn P.measurable) P.inside (fun j => (P.settles.outside j).mono fun κ h hκ => h (P.sub hκ)) P.selected mθ hθ
  simp only [← P.parts, P.ends] at hθ'
  have keep := AtomLasers.keepsWindows (k₁ := k₁) (k₂ := k₂) u₁ u₂ hσ hρ P.long φ₁ φ₂ (by linarith [sizeOf₂_nonneg (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) h)]) (eventually_size_le mθ' hθ')
  have keep' := (keep.mono (P' := fun n y => y = b₀ n ρ') fun n y hy => ⟨_, _, fly₀ n, first₀ n, hy.symm⟩).of_close (y := fun n => b n ρ') near
  filter_upwards [keep'.accidental_le P.compact mθ' hθ' e0] with n q
  exact q _ rfl

/-! ## D. `S` from whole trials -/

/-- **What several pairs in each trial cost**, for lasers that are near ideal and with a force between the atoms of a pair. When `g` times as many pairs of other pairs come as pairs, the accidental coincidences
cost `S` at most `10 g a / p`. Here `p` is the chance that a pair is selected, and `a` the chance that two atoms of different pairs have offsets that fit together, in the closed set `k` of the selected offsets. Both are those before the
pulses. `one` is `S` of the selected part of a single pair without the force. -/
theorem AtomLasers.eventually_trials {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 5) {z B : ℝ} (N : k₁.Near k₂ (bothIn E) σ ρ₀ ρ' z) (z0 : 0 ≤ z) (I : InTime A₁ A₂ B σ ρ₀ ρ') (off : z ^ 2 ≤ δ / 60) {a₀ a₁ b₀ b₁ : ℝ}
    (one : ∀ {a b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂ m, k₁.Flight k₂ c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ φ₁ φ₂ m, a φ₁ φ₂ m 0 = extend (ψ m)) →
      ∀ᶠ m in atTop, ∀ e : ℝ → ℝ → Fin 2 → Fin 2 → ℝ, (∀ φ₁ φ₂ i j, 0 ≤ e φ₁ φ₂ i j) → (∀ φ₁ φ₂, total (e φ₁ φ₂) ≤ otherPairs (b φ₁ φ₂ m ρ')) →
        2 * √2 - δ < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn E) (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j) a₀ a₁ b₀ b₁)
    {a c b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (forced : ∀ φ₁ φ₂ n, k₁.ForcedFlight k₂ W c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ n) (c φ₁ φ₂ n) (b φ₁ φ₂ n))
    (begins : ∀ φ₁ φ₂ n, a φ₁ φ₂ n 0 = extend (χ n)) {ε g : ℝ} (ε0 : 0 < ε) (g0 : 0 ≤ g) :
    ∀ᶠ n in atTop, ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
      2 * √2 - δ - ε - 10 * g * accidental (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) h) k / (sizeOf₂ f ^ 2 * sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) h) ^ 2) <
        trialS (Measure.dirac ()) ρ e₁ e₂ (fun φ₁ φ₂ _ => pairLaw r₁ r₂ (b φ₁ φ₂ n ρ')) (rungSet E) a₀ a₁ b₀ b₁ := by
  have mD := measurableSet_bothIn P.measurable
  have f0 := P.some
  obtain ⟨F, hF⟩ : ∃ F, F = sizeOf₂ f := ⟨_, rfl⟩
  rw [← hF] at f0
  obtain ⟨N₁, hN⟩ : ∃ N, N = sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) h) := ⟨_, rfl⟩
  have N0 : 0 < N₁ := by
    refine lt_of_lt_of_le f0 ?_
    rw [hF, hN, ← P.ends, ← sizeOf₂_extend (ρ₁ := ρ₁) (ρ₂ := ρ₂)]
    refine sizeOf₂_le_whole (D := bothIn E) (fun j => ?_) fun j => (P.settles.outside j).mono fun κ h hκ => h (P.sub hκ)
    rcases extend_cases f j with ⟨i, -, h⟩ | ⟨-, h⟩
    · rw [h]; exact P.inside i
    · rw [h]; filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h _; exact h
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = accidental (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) h) k := ⟨_, rfl⟩
  have A00 : 0 ≤ A₀ := by rw [hA₀]; exact accidental_nonneg _ _
  obtain ⟨e, he⟩ : ∃ e, e = ε * (F ^ 2 * N₁ ^ 2) / (20 * g + 1) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : 20 * g * e ≤ ε * (F ^ 2 * N₁ ^ 2) := by
    have : (20 * g + 1) * e = ε * (F ^ 2 * N₁ ^ 2) := by rw [he]; field_simp
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = ε * F ^ 2 / 160 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  -- the selected part alone, without the force
  choose a' b' plain first using fun φ₁ φ₂ n => k₁.exists_flight k₂ c₁ c₂ (t n) hσ hρ φ₁ φ₂ (extend (ψ n))
  have few := fun φ₁ φ₂ => AtomLasers.eventually_others_le N z0 I P.long (φ₁ := φ₁) (φ₂ := φ₂) mD P.inside P.some δ0 δ1 off P.selected
  have near := fun φ₁ φ₂ => AtomLasers.eventually_seen_near (r₁ := r₁) (r₂ := r₂) P W a0 kin₁ kin₂ u₁ u₂ hσ hρ (plain φ₁ φ₂) (forced φ₁ φ₂) (first φ₁ φ₂) (begins φ₁ φ₂) x0
  have acc := fun φ₁ φ₂ => AtomLasers.eventually_accidental P W a0 kin₁ kin₂ u₁ u₂ hσ hρ (forced φ₁ φ₂) (begins φ₁ φ₂) e0
  have all := fun φ₁ φ₂ => (few φ₁ φ₂).and ((near φ₁ φ₂).and (acc φ₁ φ₂))
  have size : Tendsto (fun n => sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (χ n)) ^ 2) atTop (𝓝 (N₁ ^ 2)) := by
    simp only [hN, sizeOf₂_extend]
    exact (tendsto_sizeOf₂ P.whole fun n => sizeOf₂_freeStart (t n) h).pow 2
  filter_upwards [one plain first, all a₀ b₀, all a₀ b₁, all a₁ b₀, all a₁ b₁, size.eventually (lt_mem_nhds (show 9 / 10 * N₁ ^ 2 < N₁ ^ 2 by linarith [sq_pos_of_pos N0])), P.long.eventually_ge_atTop (σ - ρ₀)]
    with n sq l1 l2 l3 l4 s1 tn ρ hm0 hm ho e₁ e₂ h₁ h₁' h₂ h₂'
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (χ n)) ^ 2 := ⟨_, rfl⟩
  rw [← hZ] at s1
  have Zle := s1.le
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) Zle
  have sb : ∀ φ₁ φ₂, sizeOf₂ (b φ₁ φ₂ n ρ') ^ 2 = Z := fun φ₁ φ₂ => by
    obtain ⟨M, m₁, n₁⟩ := k₁.one c₁ φ₁
    obtain ⟨M', m₂, n₂⟩ := k₂.one c₂ φ₂
    rw [(forced φ₁ φ₂ n).size_eq m₁ n₁ m₂ n₂ hσ hρ (by linarith), begins, hZ]
  have sb0 : ∀ φ₁ φ₂, 0 < sizeOf₂ (b φ₁ φ₂ n ρ') := fun φ₁ φ₂ => (sizeOf₂_nonneg _).lt_of_ne' fun h => by
    have := sb φ₁ φ₂
    rw [h] at this; norm_num at this; linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → Prop, G = fun φ₁ φ₂ => 9 / 10 * F ^ 2 ≤ ∑ i, countIn (bothIn E) (b' φ₁ φ₂ n ρ' (rung₂ i)) ∧
      (∀ i j, |seen r₁ r₂ (bothIn E) (b φ₁ φ₂ n ρ') i j - seen r₁ r₂ (bothIn E) (b' φ₁ φ₂ n ρ') i j| ≤ x) ∧ accidental (b φ₁ φ₂ n ρ') k ≤ A₀ + e := ⟨_, rfl⟩
  have settings : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), G φ₁ φ₂ := by
    rw [hG, hA₀, hF]
    rintro φ₁ (rfl | rfl) φ₂ (rfl | rfl)
    exacts [⟨(l1.1 (plain _ _ n) (first _ _ n)).1, l1.2⟩, ⟨(l2.1 (plain _ _ n) (first _ _ n)).1, l2.2⟩, ⟨(l3.1 (plain _ _ n) (first _ _ n)).1, l3.2⟩, ⟨(l4.1 (plain _ _ n) (first _ _ n)).1, l4.2⟩]
  rw [hG] at settings
  have α0 : 0 ≤ (A₀ + e) / Z ^ 2 := by positivity
  have sq' := sq (fun φ₁ φ₂ i j => seen r₁ r₂ (bothIn E) (b' φ₁ φ₂ n ρ') i j - countIn (bothIn E) (b' φ₁ φ₂ n ρ' (rung₂ (i, j)))) (fun φ₁ φ₂ i j => sub_nonneg.2 (count_le_seen r₁ r₂ _ i j)) fun φ₁ φ₂ => total_seen_sub_le r₁ r₂ mD _
  simp only [add_sub_cancel] at sq'
  have key := trialS_gt (ν := Measure.dirac ()) (ρ := ρ) hm0 hm g0 ho h₁ h₁' h₂ h₂' (μ := fun φ₁ φ₂ _ => pairLaw r₁ r₂ (b φ₁ φ₂ n ρ')) (O := rungSet E) (measurableSet_rungSet P.measurable) (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c := fun φ₁ φ₂ _ i j => seen r₁ r₂ (bothIn E) (b φ₁ φ₂ n ρ') i j) (p := fun φ₁ φ₂ _ i j => seen r₁ r₂ (bothIn E) (b' φ₁ φ₂ n ρ') i j) (Z := Z) (T := 9 / 10 * F ^ 2) (r := (8 * x + g * Z * ((A₀ + e) / Z ^ 2)) / (9 / 10 * F ^ 2)) (x := x)
    (S := 2 * √2 - δ) Z0 (by positivity) x0 (fun φ₁ φ₂ _ => isProbabilityMeasure_pairLaw (sb0 _ _))
    (fun φ₁ φ₂ _ i j => by rw [pairLaw_seen r₁ r₂ (sb0 _ _) P.measurable, sb]) (fun _ _ _ _ _ => seen_nonneg _ _ _ _ _) (fun φ₁ φ₂ _ i j => ?_) (fun _ _ _ _ => aestronglyMeasurable_const)
    (fun φ₁ m₁ φ₂ m₂ _ i j => (settings φ₁ m₁ φ₂ m₂).2.1 i j)
    (fun φ₁ m₁ φ₂ m₂ _ => (settings φ₁ m₁ φ₂ m₂).1.trans ?_)
    (fun {ι} _ ν' _ _ _ => by simpa only [integral_const, probReal_univ, one_smul] using sq')
    (α := (A₀ + e) / Z ^ 2) α0 (fun φ₁ m₁ φ₂ m₂ _ => ?_) (div_mul_cancel₀ _ (by positivity)).ge
  · refine lt_of_le_of_lt ?_ key
    have cost := accidental_cost_le (u := F ^ 2) (N := N₁ ^ 2) (by positivity) hx.le ε0 g0 (by positivity) Zle A00 e0.le e1
    rw [← hA₀, ← hF, ← hN]
    linarith
  · rw [← sb φ₁ φ₂, sizeOf₂_sq]
    refine (Finset.single_le_sum (f := fun j => seen r₁ r₂ (bothIn E) (b φ₁ φ₂ n ρ') i j) (fun j _ => seen_nonneg _ _ _ _ _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun i => ∑ j, seen r₁ r₂ (bothIn E) (b φ₁ φ₂ n ρ') i j) (fun i _ => Finset.sum_nonneg fun j _ => seen_nonneg _ _ _ _ _) (Finset.mem_univ i)).trans ((sum_seen_le r₁ r₂ _).trans (Finset.sum_le_sum fun s _ => ?_)))
    rw [norm_sq_packet]
    exact setIntegral_le_integral (integrable_norm_sq_packet _) (ae_of_all _ fun _ => sq_nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    linarith [count_le_seen r₁ r₂ (D := bothIn E) (b' φ₁ φ₂ n ρ') 0 0, count_le_seen r₁ r₂ (D := bothIn E) (b' φ₁ φ₂ n ρ') 0 1, count_le_seen r₁ r₂ (D := bothIn E) (b' φ₁ φ₂ n ρ') 1 0, count_le_seen r₁ r₂ (D := bothIn E) (b' φ₁ φ₂ n ρ') 1 1]
  · refine (sum_accidental_le (sb0 φ₁ φ₂) P.measurable).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sb]
    refine div_le_div_of_nonneg_right (le_trans ?_ (settings φ₁ m₁ φ₂ m₂).2.2) (sq_nonneg _)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono P.sub)

end Flights

end PhyslibColdAtoms.Scattering
