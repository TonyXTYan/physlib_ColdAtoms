/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LightPulse
import PhyslibColdAtoms.Scattering.SpreadOut

/-!
# A force between two atoms during and between their pulses

## Overview

`SquareFlight` lets the two atoms of a pair fly through their lasers without a force between them. Here the force acts all the time: during the mirror pulses, on the way to the splitting pulses, and during these. The atoms have spread out by then, so
the force has nothing left to act on, and long flights end as they do without it.

## Key results

* `PairForce` : the force between two atoms, for each pair of states before and after. It may let the atoms swap an excitation.
* `PairForce.ofPotential` : every bounded potential that falls like `1/r²` or faster is one.
* `Lasers.withForce`, `push_withForce` : the lasers together with the force.
* `ForcedPulses` : **the flight of a pair with the force at all times.**
* `tendsto_forced_pulse` : a pulse with the force ends as without it.
* `tendsto_forced_way` : so does the way between the pulses.
* `tendsto_forced` : **so does the whole flight.**

## Hypotheses

The force is a bounded and continuous potential for each pair of states, square-integrable in the distance vector (`Reach`). All states of a pair have the kinetic energy of two free atoms, up to shifts of the momenta and constants. The result is a limit for
long flights, and no rate is given.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-! ## A. The force -/

/-- **A force between two atoms.** `V i j x` is the energy over `ħ` that takes the pair from the states `j` to the states `i` at the places `x` of the two atoms. For `i = j` it is an ordinary potential. The force may also change the
states of both atoms, as when they swap an excitation, but not of one atom alone. It is at most `reach (x₁ - x₂)`, and this is square-integrable. -/
structure PairForce (ι₁ ι₂ : Type*) where
  V : ι₁ × ι₂ → ι₁ × ι₂ → Both Space3 Space3 → ℂ
  reach : Space3 → ℝ
  cont : ∀ i j, Continuous (V i j)
  within : ∀ i j, Reach (V i j) reach
  real : ∀ i j x, conj (V i j x) = V j i x

namespace PairForce

variable (F : PairForce ι₁ ι₂)

/-- The push of the force on the amplitudes without their free phases. -/
noncomputable def push (E : ι₁ × ι₂ → Both Space3 Space3 → ℝ) (s : ℝ) (a : ι₁ × ι₂ → Packet (Both Space3 Space3)) (i : ι₁ × ι₂) : Packet (Both Space3 Space3) :=
  -Complex.I • ∑ j, if i.1 = j.1 ↔ i.2 = j.2 then mult (fun κ => ph (s * E i κ)) (atPlace (F.V i j) 1 (mult (fun κ => ph (-(s * E j κ))) (a j))) else 0

omit [DecidableEq ι₁] [DecidableEq ι₂] in
lemma exists_bound : ∃ C, 0 ≤ C ∧ ∀ i j x, ‖F.V i j x‖ ≤ C := by
  choose C hC using fun p : (ι₁ × ι₂) × (ι₁ × ι₂) => (F.within p.1 p.2).bdd
  obtain ⟨M, hM⟩ := Finite.exists_le fun p => C p
  exact ⟨max M 0, le_max_right _ _, fun i j x => (hC (i, j) x).trans ((hM (i, j)).trans (le_max_left _ _))⟩

omit [Fintype ι₁] [Fintype ι₂] in
/-- **Every force that falls like `1/r²` or faster is such a force**, with a bounded and continuous potential `v i` for each pair of states `i`. This holds for the `1/r³` between two dipoles and the `1/r⁶` between two atoms in their ground states. -/
noncomputable def ofPotential (v : ι₁ × ι₂ → Space3 → ℝ) (cv : ∀ i, Continuous (v i)) (C : ℝ) (h : ∀ i x, |v i x| ≤ C / (1 + ‖x‖) ^ 2) : PairForce ι₁ ι₂ where
  V i j x := if i = j then ((v i (x.fst - x.snd) : ℝ) : ℂ) else 0
  reach x := |C| / (1 + ‖x‖) ^ 2
  cont i j := by
    have c1 : Continuous fun κ : Both Space3 Space3 => κ.fst := (WithLp.fstL 2 ℝ Space3 Space3).continuous
    have c2 : Continuous fun κ : Both Space3 Space3 => κ.snd := (WithLp.sndL 2 ℝ Space3 Space3).continuous
    split_ifs
    · exact Complex.continuous_ofReal.comp ((cv i).comp (c1.sub c2))
    · exact continuous_const
  within i j := by
    have c1 : Continuous fun κ : Both Space3 Space3 => κ.fst := (WithLp.fstL 2 ℝ Space3 Space3).continuous
    have c2 : Continuous fun κ : Both Space3 Space3 => κ.snd := (WithLp.sndL 2 ℝ Space3 Space3).continuous
    have le : ∀ x : Both Space3 Space3, ‖(if i = j then ((v i (x.fst - x.snd) : ℝ) : ℂ) else 0 : ℂ)‖ ≤ |C| / (1 + ‖x.fst - x.snd‖) ^ 2 := fun x => by
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact (h i _).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
      · rw [norm_zero]; positivity
    refine ⟨?_, by fun_prop, ⟨|C|, fun x => (le x).trans (div_le_self (abs_nonneg C) (one_le_pow₀ (by linarith [norm_nonneg (x.fst - x.snd)])))⟩, ?_, le⟩
    · split_ifs
      · exact (Complex.continuous_ofReal.comp ((cv i).comp (c1.sub c2))).measurable
      · exact measurable_const
    · have k := (integrable_one_add_norm (E := Space3) (μ := volume) (r := 4) (by simp; norm_num)).const_mul (C ^ 2)
      refine k.congr (ae_of_all _ fun x => ?_)
      have p : 0 < 1 + ‖x‖ := by positivity
      beta_reduce
      rw [div_pow, sq_abs, ← pow_mul, Real.rpow_neg p.le, div_eq_mul_inv, show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  real i j x := by
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, map_zero]

end PairForce

/-- **The lasers of a pair together with the force between its atoms**, at the time `T` after the collision. -/
noncomputable def Lasers.withForce (L : Lasers (ι₁ × ι₂) (Both Space3 Space3)) (F : PairForce ι₁ ι₂) (T : ℝ) : Lasers (ι₁ × ι₂) (Both Space3 Space3) where
  energy := L.energy
  strength i j s := if i.1 = j.1 ↔ i.2 = j.2 then 1 else L.strength i j s
  profile i j v := if i.1 = j.1 ↔ i.2 = j.2 then F.V i j (T • v) else L.profile i j v

/-- Lasers that act on one atom at a time. -/
def Lasers.OneByOne (L : Lasers (ι₁ × ι₂) (Both Space3 Space3)) : Prop := ∀ i j s, (i.1 = j.1 ↔ i.2 = j.2) → L.strength i j s = 0

/-- The same lasers switched off. -/
def Lasers.dark (L : Lasers (ι₁ × ι₂) (Both Space3 Space3)) : Lasers (ι₁ × ι₂) (Both Space3 Space3) := ⟨L.energy, fun _ _ _ => 0, L.profile⟩

section Basics

variable {L : Lasers (ι₁ × ι₂) (Both Space3 Space3)} (F : PairForce ι₁ ι₂) {A B : ℝ}

omit [Fintype ι₁] [Fintype ι₂] in
lemma oneByOne_pair {S₁ : Lasers ι₁ Space3} {S₂ : Lasers ι₂ Space3} {A₁ B₁ A₂ B₂ : ℝ} [Fintype ι₁] [Fintype ι₂] (h₁ : S₁.OneAtom A₁ B₁) (_h₂ : S₂.OneAtom A₂ B₂) : (pairLasers S₁ S₂).OneByOne := fun i j s h => by
  simp only [pairLasers]
  by_cases h2 : i.2 = j.2
  · rw [ite_eq_left h2, h.2 h2, h₁.diag]
  · rw [ite_eq_right h2, ite_eq_right fun h1 => h2 (h.1 h1)]

lemma atPlace_scaled (W : Both Space3 Space3 → ℂ) {T : ℝ} (hT : T ≠ 0) (f : Packet (Both Space3 Space3)) : atPlace (fun v => W (T • v)) T f = atPlace W 1 f := by
  rw [atPlace_apply, atPlace_apply]
  congr 2
  have : (fun y : Both Space3 Space3 => W (T • (2 * Real.pi / T) • y)) = fun y => W ((2 * Real.pi / 1) • y) := funext fun y => by
    rw [smul_smul]; congr 2; field_simp
  exact congrArg mult this

omit [Fintype ι₁] [Fintype ι₂] in
lemma term_withForce (h : L.OneByOne) {T : ℝ} (hT : T ≠ 0) (s : ℝ) (i j : ι₁ × ι₂) (f : Packet (Both Space3 Space3)) : (L.withForce F T).strength i j s • atPlace ((L.withForce F T).profile i j) T f =
    L.strength i j s • atPlace (L.profile i j) T f + if i.1 = j.1 ↔ i.2 = j.2 then atPlace (F.V i j) 1 f else 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = L.strength i j s := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = L.profile i j := ⟨_, rfl⟩
  have h' := h i j s
  rw [← hc] at h' ⊢
  rw [← hg]
  by_cases hij : i.1 = j.1 ↔ i.2 = j.2
  · have e1 : (L.withForce F T).strength i j s = 1 := ite_eq_left hij
    have e2 : (L.withForce F T).profile i j = fun v => F.V i j (T • v) := funext fun v => ite_eq_left hij
    have e3 : atPlace ((L.withForce F T).profile i j) T f = atPlace (F.V i j) 1 f := (congrArg (fun q => atPlace q T f) e2).trans (atPlace_scaled (F.V i j) hT f)
    refine (congrArg₂ (fun (z : ℂ) (y : Packet (Both Space3 Space3)) => z • y) e1 e3).trans ?_
    rw [h' hij]
    refine (one_smul ℂ _).trans (Eq.symm ((congrArg₂ (fun x y : Packet (Both Space3 Space3) => x + y) (zero_smul ℂ _) (ite_eq_left hij)).trans (zero_add _)))
  · have e1 : (L.withForce F T).strength i j s = c := (ite_eq_right hij).trans hc.symm
    have e2 : (L.withForce F T).profile i j = g := (funext fun v => ite_eq_right hij).trans hg.symm
    refine (congrArg₂ (fun (z : ℂ) (q : Both Space3 Space3 → ℂ) => z • atPlace q T f) e1 e2).trans ?_
    exact ((congrArg (fun y : Packet (Both Space3 Space3) => c • atPlace g T f + y) (ite_eq_right hij)).trans (add_zero _)).symm

/-- **The push of the lasers and of the force add up.** -/
lemma push_withForce (h : L.OneByOne) {T : ℝ} (hT : T ≠ 0) (s : ℝ) (a : ι₁ × ι₂ → Packet (Both Space3 Space3)) : (L.withForce F T).push T s a = L.push T s a + F.push L.energy s a := by
  funext i
  obtain ⟨M, hM⟩ : ∃ M, M = mult (fun κ => ph (s * L.energy i κ)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ι₁ × ι₂ → Packet (Both Space3 Space3), x = fun j => mult (fun κ => ph (-(s * L.energy j κ))) (a j) := ⟨_, rfl⟩
  have k : ∀ j, (L.withForce F T).strength i j s • M (atPlace ((L.withForce F T).profile i j) T (x j)) =
      L.strength i j s • M (atPlace (L.profile i j) T (x j)) + if i.1 = j.1 ↔ i.2 = j.2 then M (atPlace (F.V i j) 1 (x j)) else 0 := fun j => by
    have q := congrArg M (term_withForce F h hT s i j (x j))
    rw [map_add, map_smul, map_smul] at q
    refine q.trans (congrArg _ ?_)
    split_ifs
    · rfl
    · exact map_zero _
  rw [hM, hx] at k
  refine (congrArg (fun y => -Complex.I • y) ((Finset.sum_congr rfl fun j _ => k j).trans Finset.sum_add_distrib)).trans ?_
  exact smul_add _ _ _

lemma regular_withForce (hL : L.Regular A B) (T : ℝ) : ∃ A' B', 0 ≤ A' ∧ (L.withForce F T).Regular A' B' := by
  obtain ⟨C, C0, hC⟩ := F.exists_bound
  refine ⟨max 1 A, max C B, zero_le_one.trans (le_max_left _ _), hL.energy, fun i j => ?_, fun i j s => ?_, fun i j v => ?_⟩
  · simp only [Lasers.withForce]
    split_ifs
    · exact (F.cont i j).comp (continuous_const_smul T)
    · exact hL.profile i j
  · simp only [Lasers.withForce]
    split_ifs
    · rw [norm_one]; exact le_max_left _ _
    · exact (hL.strength_le i j s).trans (le_max_right _ _)
  · simp only [Lasers.withForce]
    split_ifs
    · exact (hC i j _).trans (le_max_left _ _)
    · exact (hL.profile_le i j v).trans (le_max_right _ _)

omit [Fintype ι₁] [Fintype ι₂] in
lemma hermitian_withForce (hL : L.Hermitian) (T : ℝ) : (L.withForce F T).Hermitian := fun i j s v => by
  have e : (i.1 = j.1 ↔ i.2 = j.2) ↔ (j.1 = i.1 ↔ j.2 = i.2) := by rw [eq_comm, @eq_comm _ i.2]
  simp only [Lasers.withForce]
  by_cases h : i.1 = j.1 ↔ i.2 = j.2
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (e.1 h), ite_eq_left (e.1 h), one_mul, one_mul, F.real]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h' => h (e.2 h'), ite_eq_right fun h' => h (e.2 h'), hL]

omit [Fintype ι₁] [Fintype ι₂] in
lemma switched_withForce (hL : Lasers.Switched fun s i j => L.strength i j s) (T : ℝ) : Lasers.Switched fun s i j => (L.withForce F T).strength i j s := by
  have c : Continuous fun x : ι₁ × ι₂ → ι₁ × ι₂ → ℂ => fun i j : ι₁ × ι₂ => if i.1 = j.1 ↔ i.2 = j.2 then (1 : ℂ) else x i j := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    split_ifs <;> fun_prop
  exact hL.map c

/-- **Every start has a motion in the lasers with the force.** -/
theorem exists_forced (hL : L.Sound A B) (T : ℝ) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (x : ι₁ × ι₂ → Packet (Both Space3 Space3)) : ∃ a, (L.withForce F T).Moves T s₀ s₁ a ∧ a s₀ = x := by
  obtain ⟨A', B', -, R⟩ := regular_withForce F hL.regular T
  exact Lasers.solvable R (switched_withForce F hL.switched T) T hs x

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] in
lemma sound_dark (hL : L.Sound A B) : L.dark.Sound A B :=
  ⟨⟨hL.regular.energy, hL.regular.profile, fun _ _ _ => by simp [Lasers.dark, hL.nonneg], hL.regular.profile_le⟩, hL.nonneg, fun i j s v => by simp [Lasers.dark],
    fun s => ⟨⟨1, one_pos, fun _ _ _ => 0, continuous_const, fun _ _ => rfl⟩, 1, one_pos, fun _ _ _ => 0, continuous_const, fun _ _ => rfl⟩⟩

omit [DecidableEq ι₁] [DecidableEq ι₂] in
lemma push_dark (T s : ℝ) (a : ι₁ × ι₂ → Packet (Both Space3 Space3)) : L.dark.push T s a = 0 := by
  funext i; simp [Lasers.push, Lasers.dark]

/-! ## B. How far the force takes the pair -/

/-- The size of the push of the force. -/
lemma norm_force_le (E : ι₁ × ι₂ → Both Space3 Space3 → ℝ) (mE : ∀ i, Measurable (E i)) (s : ℝ) (a : ι₁ × ι₂ → Packet (Both Space3 Space3)) :
    sizeOf₂ (F.push E s a) ≤ ∑ i, ∑ j, ‖atPlace (F.V i j) 1 (mult (fun κ => ph (-(s * E j κ))) (a j))‖ := by
  refine (sizeOf₂_le_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [PairForce.push, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs
  · rw [norm_mult_ph (θ := fun κ => s * E i κ) ((mE i).const_mul s)]
  · rw [norm_zero]; exact norm_nonneg _

/-- **The force takes a pair away from a given motion by at most the time integral of its push** on that motion. -/
theorem forced_sub_le (hL : L.Sound A B) (h : L.OneByOne) {T : ℝ} (hT : T ≠ 0) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {a d : ℝ → ι₁ × ι₂ → Packet (Both Space3 Space3)} (ha : L.Moves T s₀ s₁ a) (hd : (L.withForce F T).Moves T s₀ s₁ d) {ε : ℝ}
    (small : ∀ s ∈ Ico s₀ s₁, sizeOf₂ (F.push L.energy s (a s)) ≤ ε) : sizeOf₂ (d s₁ - a s₁) ≤ sizeOf₂ (d s₀ - a s₀) + ε * (s₁ - s₀) := by
  obtain ⟨A', B', A0, R⟩ := regular_withForce F hL.regular T
  have k := sizeOf₂_le (L := L.withForce F T) (d := fun s => d s - a s) (e := fun s => F.push L.energy s (a s)) (H := fun s => ε * s) (H' := fun _ => ε) (T := T) R (hermitian_withForce F hL.hermitian T) hs (hd.cont.sub ha.cont)
    (fun s hs' => ((hd.deriv s hs').sub (ha.deriv s hs')).congr_deriv (by
      rw [← Lasers.push_sub, push_withForce F h hT s (a s)]; abel)) (by fun_prop) (fun s _ => by simpa using ((hasDerivAt_id s).const_mul ε).hasDerivWithinAt) small
  rwa [← mul_sub] at k

end Basics

/-! ## C. The force has nothing left to act on -/

section Fades

variable {L : Lasers (ι₁ × ι₂) (Both Space3 Space3)} (F : PairForce ι₁ ι₂) {A B : ℝ}

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The velocities that belong to kinetic energies. -/
lemma exists_flies {α₁ α₂ : ℝ} (kin : ∀ j, Kinetic α₁ α₂ (L.energy j)) : ∃ v, L.Flies v ∧ ∀ i, Continuous (v i) := by
  choose b c h using kin
  have c1 : Continuous fun κ : Both Space3 Space3 => κ.fst := (WithLp.fstL 2 ℝ Space3 Space3).continuous
  have c2 : Continuous fun κ : Both Space3 Space3 => κ.snd := (WithLp.sndL 2 ℝ Space3 Space3).continuous
  have cv : ∀ i, Continuous fun κ : Both Space3 Space3 => WithLp.toLp 2 ((2 * α₁) • κ.fst, (2 * α₂) • κ.snd) + b i := fun i =>
    ((WithLp.prod_continuous_toLp 2 Space3 Space3).comp ((c1.const_smul (2 * α₁)).prodMk (c2.const_smul (2 * α₂)))).add continuous_const
  refine ⟨_, ⟨fun i => (cv i).measurable, fun _ η => α₁ * ‖η.fst‖ ^ 2 + α₂ * ‖η.snd‖ ^ 2, fun i η κ ε => ?_⟩, cv⟩
  have e : ⟪η, WithLp.toLp 2 ((2 * α₁) • κ.fst, (2 * α₂) • κ.snd)⟫_ℝ = 2 * α₁ * ⟪η.fst, κ.fst⟫_ℝ + 2 * α₂ * ⟪η.snd, κ.snd⟫_ℝ := by
    rw [both_inner η]; exact congrArg₂ (· + ·) (inner_smul_right _ _ _) (inner_smul_right _ _ _)
  rw [h, h, inner_add_right, e, WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd, norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [real_inner_comm η.fst, real_inner_comm η.snd, real_inner_comm η (b i)]
  ring

/-- One term of the push of the force, on a pair that is close to a sum of free parts. -/
lemma eventually_term_small {β : Type*} [Fintype β] {W : Both Space3 Space3 → ℂ} {g : Space3 → ℝ} (R : Reach W g) {E : Both Space3 Space3 → ℝ} (cE : Continuous E) {Θ : β → ℕ → Both Space3 Space3 → ℝ} {τ τ' : β → ℕ → ℝ}
    (kin : ∀ b n, Kinetic (τ b n) (τ' b n) (Θ b n)) (lim : ∀ b, Tendsto (τ b) atTop atTop) {s₀ s₁ : ℝ} {x : ℕ → ℝ → Packet (Both Space3 Space3)} {y : β → ℝ → Packet (Both Space3 Space3)}
    (cy : ∀ b, ContinuousOn (fun s => mult (fun κ => ph (-(s * E κ))) (y b s)) (Icc s₀ s₁)) (near : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc s₀ s₁, ‖x n s - ∑ b, mult (fun κ => ph (-Θ b n κ)) (y b s)‖ < ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc s₀ s₁, ‖atPlace W 1 (mult (fun κ => ph (-(s * E κ))) (x n s))‖ ≤ ε := by
  obtain ⟨C, hC⟩ := R.bdd
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have small : ∀ᶠ n in atTop, ∀ b, ∀ s ∈ Icc s₀ s₁, ‖atPlace W 1 (mult (fun κ => ph (-Θ b n κ)) (mult (fun κ => ph (-(s * E κ))) (y b s)))‖ ≤ ε / (2 * (Fintype.card β + 1)) := by
    refine eventually_all.2 fun b => ?_
    refine eventually_small_on_path (D := fun n => ((atPlace W 1 ∘L mult (fun κ => ph (-Θ b n κ)) : Packet (Both Space3 Space3) →L[ℂ] Packet (Both Space3 Space3))).toLinearMap.toAddMonoidHom) (C := C) (fun n v => ?_)
      (fun v => R.tendsto_zero (kin b) (lim b) v) (cy b) (by positivity)
    refine (norm_atPlace_le R.meas hC 1 (mult (fun κ => ph (-Θ b n κ)) v)).trans (le_of_eq ?_)
    exact congrArg _ (norm_mult_ph (θ := fun κ => -Θ b n κ) (kin b n).continuous.measurable.neg v)
  filter_upwards [small, near (ε / (2 * (C + 1))) (by positivity)] with n h1 h2 s hs
  have mE : Measurable fun κ => -(s * E κ) := (cE.measurable.const_mul s).neg
  have split : atPlace W 1 (mult (fun κ => ph (-(s * E κ))) (x n s)) = atPlace W 1 (mult (fun κ => ph (-(s * E κ))) (x n s - ∑ b, mult (fun κ => ph (-Θ b n κ)) (y b s))) +
      ∑ b, atPlace W 1 (mult (fun κ => ph (-Θ b n κ)) (mult (fun κ => ph (-(s * E κ))) (y b s))) := by
    have e : ∀ b, mult (fun κ => ph (-Θ b n κ)) (mult (fun κ => ph (-(s * E κ))) (y b s)) = mult (fun κ => ph (-(s * E κ))) (mult (fun κ => ph (-Θ b n κ)) (y b s)) := fun b => by
      rw [mult_mult (tame_ph_neg (kin b n).continuous.measurable) (tame_ph mE), mult_mult (tame_ph mE) (tame_ph_neg (kin b n).continuous.measurable)]
      simp only [mul_comm]
    simp only [e, ← map_sum]
    rw [← map_add, ← map_add, sub_add_cancel]
  rw [split]
  have b1 := norm_atPlace_le R.meas hC 1 (mult (fun κ => ph (-(s * E κ))) (x n s - ∑ b, mult (fun κ => ph (-Θ b n κ)) (y b s)))
  rw [norm_mult_ph (θ := fun κ => -(s * E κ)) mE] at b1
  have b2 : C * ‖x n s - ∑ b, mult (fun κ => ph (-Θ b n κ)) (y b s)‖ ≤ ε / 2 := by
    calc _ ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul (by linarith) (h2 s hs).le (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  have b3 : ‖∑ b, atPlace W 1 (mult (fun κ => ph (-Θ b n κ)) (mult (fun κ => ph (-(s * E κ))) (y b s)))‖ ≤ ε / 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ => h1 b s hs).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    calc (Fintype.card β : ℝ) * (ε / (2 * (Fintype.card β + 1))) ≤ (Fintype.card β + 1) * (ε / (2 * (Fintype.card β + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  exact (norm_add_le _ _).trans (by linarith)

/-- **During a pulse the push of the force falls to zero**, for a pair that starts as a sum of free parts. -/
theorem eventually_push_small (S : L.Sound A B) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {β : Type*} [Fintype β] {Θ : β → ℕ → Both Space3 Space3 → ℝ} {τ τ' : β → ℕ → ℝ} (kin : ∀ b n, Kinetic (τ b n) (τ' b n) (Θ b n))
    (lim : ∀ b, Tendsto (τ b) atTop atTop) {u : β → Both Space3 Space3 → Both Space3 Space3} (cu : ∀ b, Measurable (u b)) (h : ∀ b η κ, Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) atTop (𝓝 ⟪η, u b κ⟫_ℝ)) {s₀ s₁ : ℝ}
    {W : β → ℝ → Both Space3 Space3 → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ} (hW : ∀ b, L.Turns (u b) s₀ s₁ (W b)) (G : β → ι₁ × ι₂ → Packet (Both Space3 Space3)) {a : ℕ → ℝ → ι₁ × ι₂ → Packet (Both Space3 Space3)}
    (ha : ∀ n, L.Moves (T n) s₀ s₁ (a n)) (start : Tendsto (fun n => ‖a n s₀ - branchSum (fun b => Θ b n) fun b => turned (W b s₀) (G b)‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc s₀ s₁, sizeOf₂ (F.push L.energy s (a n s)) ≤ ε := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (ι₁ × ι₂) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have key : ∀ᶠ n in atTop, ∀ i j, ∀ s ∈ Icc s₀ s₁, ‖atPlace (F.V i j) 1 (mult (fun κ => ph (-(s * L.energy j κ))) (a n s j))‖ ≤ ε / (N * N + 1) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    refine eventually_term_small (F.within i j) (S.regular.energy j) kin lim (x := fun n s => a n s j) (y := fun b s => turned (W b s) (G b) j) (fun b => (hW b).continuousOn_phase_turned S.regular.energy (G b) j) (fun δ hδ => ?_) (by positivity)
    filter_upwards [Lasers.Moves.eventually_branches S.regular S.nonneg hT (fun b n => (kin b n).continuous.measurable) cu h hW G ha start hδ] with n hn s hs
    exact (norm_le_pi_norm (a n s - branchSum (fun b => Θ b n) fun b => turned (W b s) (G b)) j).trans_lt (hn s hs)
  filter_upwards [key] with n hn s hs
  refine (norm_force_le F L.energy (fun i => (S.regular.energy i).measurable) s (a n s)).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hn i j s hs).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hN]
  calc N * (N * (ε / (N * N + 1))) = (N * N) / (N * N + 1) * ε := by ring
    _ ≤ 1 * ε := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
    _ = ε := one_mul _

/-- **A pulse with the force ends as without it**, after a long flight. -/
theorem tendsto_forced_pulse (S : L.Sound A B) (o : L.OneByOne) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {a d : ℕ → ℝ → ι₁ × ι₂ → Packet (Both Space3 Space3)} (ha : ∀ n, L.Moves (T n) s₀ s₁ (a n))
    (small : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc s₀ s₁, sizeOf₂ (F.push L.energy s (a n s)) ≤ ε) (hd : ∀ n, (L.withForce F (T n)).Moves (T n) s₀ s₁ (d n)) (start : Tendsto (fun n => sizeOf₂ (d n s₀ - a n s₀)) atTop (𝓝 0)) :
    Tendsto (fun n => sizeOf₂ (d n s₁ - a n s₁)) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have q : 0 < ε / (2 * (s₁ - s₀ + 1)) := by have : 0 ≤ s₁ - s₀ := sub_nonneg.2 hs; positivity
  filter_upwards [small _ q, start.eventually (gt_mem_nhds (half_pos hε)), hT.eventually_gt_atTop 0] with n h1 h2 h3
  rw [Real.norm_of_nonneg (sizeOf₂_nonneg _)]
  have k := forced_sub_le F S o h3.ne' hs (ha n) (hd n) fun s hs' => h1 s (Ico_subset_Icc_self hs')
  have : ε / (2 * (s₁ - s₀ + 1)) * (s₁ - s₀) ≤ ε / 2 := by
    have p : 0 ≤ s₁ - s₀ := sub_nonneg.2 hs
    calc _ ≤ ε / (2 * (s₁ - s₀ + 1)) * (s₁ - s₀ + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  linarith

/-! ## D. The way between the pulses -/

/-- The push of the force on a sum of free parts that are at rest in the frame without free phases. -/
lemma push_parts_le {β : Type*} [Fintype β] {E : ι₁ × ι₂ → Both Space3 Space3 → ℝ} {α₁ α₂ : ℝ} (kin : ∀ j, Kinetic α₁ α₂ (E j)) (a0 : 0 < α₁) {e : β → Both Space3 Space3 → ℝ} (kin' : ∀ b, Kinetic α₁ α₂ (e b))
    {H : β → ι₁ × ι₂ → Packet (Both Space3 Space3)} {K : ℝ} (hK : ∀ b j, ∀ {W : Both Space3 Space3 → ℂ}, Reach W F.reach → ∀ {α₁ α₂ : ℝ} {E : Both Space3 Space3 → ℝ}, Kinetic α₁ α₂ E → 0 < α₁ →
      ‖atPlace W 1 (mult (fun κ => ph (-E κ)) (H b j))‖ ≤ K / √(α₁ ^ 3)) (K0 : 0 ≤ K) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    sizeOf₂ (F.push E s (branchSum (fun b κ => t * e b κ) H)) ≤ Fintype.card (ι₁ × ι₂) * (Fintype.card (ι₁ × ι₂) * (Fintype.card β * (K / √((t * α₁) ^ 3)))) := by
  refine (norm_force_le F E (fun i => (kin i).continuous.measurable) s _).trans ?_
  have one : ∀ i j, ‖atPlace (F.V i j) 1 (mult (fun κ => ph (-(s * E j κ))) (branchSum (fun b κ => t * e b κ) H j))‖ ≤ Fintype.card β * (K / √((t * α₁) ^ 3)) := fun i j => by
    rw [branchSum, map_sum, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K / √((t * α₁) ^ 3)) fun b _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
    have k := ((kin' b).mul t).add ((kin j).mul s)
    have q := hK b j (F.within i j) k (by positivity)
    rw [mult_mult (tame_ph_neg ((kin j).mul s).continuous.measurable) (tame_ph_neg ((kin' b).mul t).continuous.measurable)]
    have e' : (fun κ => ph (-(s * E j κ)) * ph (-(t * e b κ))) = fun κ => ph (-(t * e b κ + s * E j κ)) := funext fun κ => by rw [← ph_add]; congr 1; ring
    rw [e']
    refine q.trans (div_le_div_of_nonneg_left K0 (by positivity) (Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) ?_ 3)))
    have : 0 ≤ s * α₁ := by positivity
    linarith
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one i j).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma tendsto_way_bound {α : ℝ} (a0 : 0 < α) (Q c : ℝ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) : Tendsto (fun n => Q * (1 / √((t n * α) ^ 3)) * (t n + c)) atTop (𝓝 0) := by
  have l : Tendsto (fun n => t n * α) atTop atTop := ht.atTop_mul_const a0
  have l1 : Tendsto (fun n => 1 / √(t n * α)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp l)
  have l2 : Tendsto (fun n => c / t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have l3 := ((l1.const_mul (Q / α)).mul (l2.const_add 1))
  rw [mul_zero, zero_mul] at l3
  refine l3.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  have p : 0 < t n * α := by positivity
  have e : √((t n * α) ^ 3) = (t n * α) * √(t n * α) := by
    rw [show (t n * α) ^ 3 = (t n * α) ^ 2 * (t n * α) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.le]
  have := Real.sqrt_pos.2 p
  rw [e]; field_simp

/-- **On the way between the pulses the force changes nothing** in the limit of a long flight, though it acts for a time that grows like the flight. The time integral of its push falls like `1/√t`. -/
theorem tendsto_forced_way (S : L.Sound A B) {α₁ α₂ : ℝ} (kin : ∀ j, Kinetic α₁ α₂ (L.energy j)) (a0 : 0 < α₁) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {σ ρ₀ : ℝ} (σ0 : 0 ≤ σ) (H : ι₁ × ι₂ → ι₁ × ι₂ → Packet (Both Space3 Space3))
    {c : ℕ → ℝ → ι₁ × ι₂ → Packet (Both Space3 Space3)} (hc : ∀ n, (L.dark.withForce F (t n)).Moves (t n) σ (t n + ρ₀) (c n))
    (start : Tendsto (fun n => ‖c n σ - branchSum (fun b κ => t n * L.energy b κ) H‖) atTop (𝓝 0)) : Tendsto (fun n => sizeOf₂ (c n (t n + ρ₀) - c n σ)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (ι₁ × ι₂) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (8 * (N * N + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  choose H' near K K0 hK using fun b j => Reach.exists_near F.reach (H b j) δ0
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : (ι₁ × ι₂) × (ι₁ × ι₂) => K p.1 p.2
  have hK' : ∀ b j, ∀ {W : Both Space3 Space3 → ℂ}, Reach W F.reach → ∀ {α₁ α₂ : ℝ} {E : Both Space3 Space3 → ℝ}, Kinetic α₁ α₂ E → 0 < α₁ → ‖atPlace W 1 (mult (fun κ => ph (-E κ)) (H' b j))‖ ≤ max M 0 / √(α₁ ^ 3) :=
    fun b j {W} R {_ _ _} k p => (hK b j R k p).trans (div_le_div_of_nonneg_right ((hM (b, j)).trans (le_max_left _ _)) (Real.sqrt_nonneg _))
  have way := tendsto_way_bound a0 (N * (N * (N * max M 0))) (ρ₀ - σ) ht
  filter_upwards [start.eventually (gt_mem_nhds (show 0 < ε / (8 * (N + 1)) by positivity)), way.eventually (gt_mem_nhds (half_pos hε)), ht.eventually_ge_atTop (σ - ρ₀), ht.eventually_gt_atTop 0] with n h1 h2 h3 h4
  obtain ⟨x, hx⟩ : ∃ x, x = branchSum (fun b κ => t n * L.energy b κ) H' := ⟨_, rfl⟩
  have rest : L.dark.Moves (t n) σ (t n + ρ₀) fun _ => x := ⟨continuousOn_const, fun s _ => by rw [push_dark]; exact hasDerivWithinAt_const _ _ _⟩
  have k := forced_sub_le F (sound_dark S) (fun _ _ _ _ => rfl) h4.ne' (by linarith) rest (hc n) (ε := N * (N * (N * (max M 0 / √((t n * α₁) ^ 3))))) fun s hs => by
    rw [hx, hN]; exact push_parts_le F kin a0 kin hK' (le_max_right _ _) h4 (σ0.trans hs.1)
  have e2 : N * (N * (N * (max M 0 / √((t n * α₁) ^ 3)))) * (t n + ρ₀ - σ) = N * (N * (N * max M 0)) * (1 / √((t n * α₁) ^ 3)) * (t n + (ρ₀ - σ)) := by ring
  rw [e2] at k
  -- the start
  have b1 : sizeOf₂ (c n σ - x) ≤ ε / 4 := by
    have s1 : c n σ - x = (c n σ - branchSum (fun b κ => t n * L.energy b κ) H) + (branchSum (fun b κ => t n * L.energy b κ) H - x) := by abel
    have s2 := Lasers.sizeOf₂_le_card (c n σ - branchSum (fun b κ => t n * L.energy b κ) H)
    have s3 : ‖branchSum (fun b κ => t n * L.energy b κ) H - x‖ ≤ N * δ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [hx, Pi.sub_apply, branchSum, branchSum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ δ fun b _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hN]))
      rw [← map_sub, norm_mult_ph (θ := fun κ => -(t n * L.energy b κ)) ((kin b).mul (t n)).continuous.measurable.neg]
      exact near b j
    have s4 := Lasers.sizeOf₂_le_card (branchSum (fun b κ => t n * L.energy b κ) H - x)
    rw [← hN] at s2 s4
    rw [s1]
    have s5 : N * (ε / (8 * (N + 1))) ≤ ε / 8 := by
      calc _ ≤ (N + 1) * (ε / (8 * (N + 1))) := by gcongr; linarith
        _ = _ := by field_simp
    have s6 : N * (N * δ) ≤ ε / 8 := by
      calc _ ≤ (N * N + 1) * δ := by nlinarith
        _ = _ := by rw [hδ]; field_simp
    linarith [sizeOf₂_add_le (c n σ - branchSum (fun b κ => t n * L.energy b κ) H) (branchSum (fun b κ => t n * L.energy b κ) H - x), mul_le_mul_of_nonneg_left h1.le N0, mul_le_mul_of_nonneg_left s3 N0]
  rw [Real.norm_of_nonneg (sizeOf₂_nonneg _)]
  have fin : c n (t n + ρ₀) - c n σ = (c n (t n + ρ₀) - x) + (x - c n σ) := by abel
  rw [fin]
  linarith [sizeOf₂_add_le (c n (t n + ρ₀) - x) (x - c n σ), sizeOf₂_sub_comm x (c n σ)]

end Fades

/-! ## E. The whole flight -/

/-- **A pair flies through a mirror pulse and a splitting pulse with a force between its atoms at all times**: during the mirror pulses (`a`), on the way (`c`), from the end of the mirror pulses at `σ` to the start `t + ρ₀` of the splitting
pulses, and during these (`b`). The time is counted from the start of the mirror pulses, and `t` is the time from the collision until then. -/
structure ForcedPulses (F : PairForce ι₁ ι₂) (M₁ N₁ : Lasers ι₁ Space3) (M₂ N₂ : Lasers ι₂ Space3) (t t' σ ρ₀ ρ₁ : ℝ) (a c b : ℝ → ι₁ × ι₂ → Packet (Both Space3 Space3)) : Prop where
  mirror : ((pairLasers M₁ M₂).withForce F t).Moves t 0 σ a
  way : ((pairLasers M₁ M₂).dark.withForce F t).Moves t σ (t + ρ₀) c
  meet : c σ = a σ
  split : ((pairLasers N₁ N₂).withForce F t').Moves t' ρ₀ ρ₁ b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c (t + ρ₀) n)

section Whole

variable (F : PairForce ι₁ ι₂) {M₁ N₁ : Lasers ι₁ Space3} {M₂ N₂ : Lasers ι₂ Space3} {A A' B B' : ℝ}

/-- **Every start has a flight with the force.** -/
theorem exists_forcedPulses (m₁ : M₁.OneAtom A B) (n₁ : N₁.OneAtom A B) (m₂ : M₂.OneAtom A' B') (n₂ : N₂.OneAtom A' B') {t t' σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (ht : σ ≤ t + ρ₀) (x : ι₁ × ι₂ → Packet (Both Space3 Space3)) :
    ∃ a c b, ForcedPulses F M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ' a c b ∧ a 0 = x := by
  obtain ⟨a, ha, a0⟩ := exists_forced F (sound_pair m₁ m₂) t hσ x
  obtain ⟨c, hc, c0⟩ := exists_forced F (sound_dark (sound_pair m₁ m₂)) t ht (a σ)
  obtain ⟨b, hb, b0⟩ := exists_forced F (sound_pair n₁ n₂) t' hρ fun n => mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c (t + ρ₀) n)
  exact ⟨a, c, b, ⟨ha, hc, c0, hb, fun n => congrFun b0 n⟩, a0⟩

omit [Fintype ι₁] [Fintype ι₂] in
lemma exists_turns_sound {ι S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] [DecidableEq ι] {L : Lasers ι S} (h : L.Sound A B) {u : S → S} (cu : Measurable u)
    {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) : ∃ W, L.Turns u s₀ s₁ W ∧ ∀ κ, W s₀ κ = 1 := by
  have sw : ∀ i j, Lasers.Switched (L.strength i j) := fun i j => h.switched.map (u := fun x : ι → ι → ℂ => x i j) (by fun_prop)
  exact Lasers.exists_turns h.regular h.nonneg (fun i j => (sw i j).measurable) (fun i j s => (sw i j).right s) cu hs

/-- **The force takes no atoms out of the pair.** -/
theorem ForcedPulses.size_eq (m₁ : M₁.OneAtom A B) (n₁ : N₁.OneAtom A B) (m₂ : M₂.OneAtom A' B') (n₂ : N₂.OneAtom A' B') {F : PairForce ι₁ ι₂} {t t' σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (ht : σ ≤ t + ρ₀)
    {a c b : ℝ → ι₁ × ι₂ → Packet (Both Space3 Space3)} (h : ForcedPulses F M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ' a c b) : sizeOf₂ (b ρ') = sizeOf₂ (a 0) := by
  have S := sound_pair m₁ m₂
  have S' := sound_pair n₁ n₂
  obtain ⟨_, _, -, R₁⟩ := regular_withForce F S.regular t
  obtain ⟨_, _, -, R₂⟩ := regular_withForce F (sound_dark S).regular t
  obtain ⟨_, _, -, R₃⟩ := regular_withForce F S'.regular t'
  rw [h.split.sizeOf₂_eq R₃ (hermitian_withForce F S'.hermitian t') ⟨hρ, le_rfl⟩, show b ρ₀ = _ from funext h.flight,
    sizeOf₂_phase (θ := fun j κ => -(t * (pairLasers M₁ M₂).energy j κ)) (fun j => ((S.regular.energy j).measurable.const_mul _).neg),
    h.way.sizeOf₂_eq R₂ (hermitian_withForce F (sound_dark S).hermitian t) ⟨ht, le_rfl⟩, h.meet, h.mirror.sizeOf₂_eq R₁ (hermitian_withForce F S.hermitian t) ⟨hσ, le_rfl⟩]

/-- **A long flight with a force between the atoms ends as without it.** `a'`, `b'` is the flight without the force and `a`, `c`, `b` the one with it, from the same start, which tends to the free pair `f`. Then the amplitudes of the two flights after
the last pulse come as close as we like, in all states and for all momenta together. -/
theorem tendsto_forced (m₁ : M₁.OneAtom A B) (n₁ : N₁.OneAtom A B) (m₂ : M₂.OneAtom A' B') (n₂ : N₂.OneAtom A' B') (e₁ : N₁.energy = M₁.energy) (e₂ : N₂.energy = M₂.energy) {α₁ α₂ : ℝ}
    (kin : ∀ j, Kinetic α₁ α₂ ((pairLasers M₁ M₂).energy j)) (a0 : 0 < α₁) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (f : ι₁ × ι₂ → Packet (Both Space3 Space3))
    {a' b' : ℕ → ℝ → ι₁ × ι₂ → Packet (Both Space3 Space3)} (plain : ∀ n, PairPulses M₁ N₁ M₂ N₂ (t n) (2 * t n) σ ρ₀ ρ' (a' n) (b' n))
    (start : Tendsto (fun n => ‖a' n 0 - fun i => mult (fun κ => ph (-(t n * (pairLasers M₁ M₂).energy i κ))) (f i)‖) atTop (𝓝 0)) {a c b : ℕ → ℝ → ι₁ × ι₂ → Packet (Both Space3 Space3)}
    (forced : ∀ n, ForcedPulses F M₁ N₁ M₂ N₂ (t n) (2 * t n) σ ρ₀ ρ' (a n) (c n) (b n)) (same : ∀ n, a n 0 = a' n 0) : Tendsto (fun n => sizeOf₂ (b n ρ' - b' n ρ')) atTop (𝓝 0) := by
  have S := sound_pair m₁ m₂
  have S' := sound_pair n₁ n₂
  have eE : (pairLasers N₁ N₂).energy = (pairLasers M₁ M₂).energy := by simp only [pairLasers, e₁, e₂]
  obtain ⟨v, fly, cv⟩ := exists_flies kin
  choose W tW W0 using fun j => exists_turns_sound S (cv j).measurable hσ
  have T0 : ∀ j F, turned (W j 0) F = F := fun j F => by rw [show W j 0 = fun _ => 1 from funext (W0 j)]; exact turned_one F
  have lim : Tendsto (fun n => t n * α₁) atTop atTop := ht.atTop_mul_const a0
  -- the first pulse
  have grad := fun (j : ι₁ × ι₂) η κ => (show Tendsto (fun n => t n * (pairLasers M₁ M₂).energy j κ - t n * (pairLasers M₁ M₂).energy j (κ - (t n)⁻¹ • η)) atTop (𝓝 ⟪η, v j κ⟫_ℝ) by
    simpa using fly.tendsto ht j η κ one_pos)
  have start' : Tendsto (fun n => ‖a' n 0 - branchSum (fun j κ => t n * (pairLasers M₁ M₂).energy j κ) fun j => turned (W j 0) (Pi.single j (f j))‖) atTop (𝓝 0) := start.congr fun n => by
    congr 2; funext i
    simp only [branchSum, T0]
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  have small1 := fun ε (hε : 0 < ε) => eventually_push_small F S ht (Θ := fun j n κ => t n * (pairLasers M₁ M₂).energy j κ) (fun j n => (kin j).mul (t n)) (fun _ => lim) fly.meas grad tW (fun j => Pi.single j (f j))
    (fun n => (plain n).mirror) start' hε
  have p1 := tendsto_forced_pulse F S (oneByOne_pair m₁ m₂) ht hσ (fun n => (plain n).mirror) small1 (fun n => (forced n).mirror) (by simp [same, sizeOf₂])
  have k1 := Lasers.Moves.tendsto_branches S.regular S.nonneg ht (Θ := fun j n κ => t n * (pairLasers M₁ M₂).energy j κ) (fun j n => ((kin j).mul (t n)).continuous.measurable) fly.meas grad tW (fun j => Pi.single j (f j))
    (fun n => (plain n).mirror) start' (right_mem_Icc.2 hσ)
  -- the way
  have p2 := tendsto_forced_way F S kin a0 ht hσ (fun j => turned (W j σ) (Pi.single j (f j))) (fun n => (forced n).way) (by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using p1.add k1)
    have := norm_add_le (a n σ - a' n σ) (a' n σ - branchSum (fun j κ => t n * (pairLasers M₁ M₂).energy j κ) fun j => turned (W j σ) (Pi.single j (f j)))
    rw [sub_add_sub_cancel] at this
    rw [(forced n).meet]
    exact this.trans (add_le_add_left ((pi_norm_le_iff_of_nonneg (sizeOf₂_nonneg _)).2 fun j => norm_le_sizeOf₂ _ j) _))
  -- the second pulse
  have p3 : Tendsto (fun n => sizeOf₂ (b n ρ₀ - b' n ρ₀)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sizeOf₂_nonneg _) (fun n => ?_) (by simpa using p2.add p1)
    have e : b n ρ₀ - b' n ρ₀ = fun j => mult (fun κ => ph (-(t n * (pairLasers M₁ M₂).energy j κ))) ((c n (t n + ρ₀) - a' n σ) j) := funext fun j => by
      rw [Pi.sub_apply, (forced n).flight, (plain n).flight, ← map_sub]; rfl
    rw [e, sizeOf₂_phase (θ := fun j κ => -(t n * (pairLasers M₁ M₂).energy j κ)) fun j => ((kin j).mul (t n)).continuous.measurable.neg]
    have := sizeOf₂_add_le (c n (t n + ρ₀) - c n σ) (c n σ - a' n σ)
    rw [sub_add_sub_cancel] at this
    rwa [← (forced n).meet]
  have cw : ∀ d : (ι₁ × ι₂) × (ι₁ × ι₂), Measurable fun κ => (1 / 2 : ℝ) • (v d.1 κ + v d.2 κ) := fun d => (((cv d.1).add (cv d.2)).const_smul (1 / 2 : ℝ)).measurable
  choose V tV V0 using fun d => exists_turns_sound S' (cw d) hρ
  have T0' : ∀ d F, turned (V d ρ₀) F = F := fun d F => by rw [show V d ρ₀ = fun _ => 1 from funext (V0 d)]; exact turned_one F
  have mid := tendsto_between S.nonneg S.regular fly ht hσ tW W0 f (fun n => (plain n).mirror) start (fun n => (plain n).flight)
  have small2 := fun ε (hε : 0 < ε) => eventually_push_small F S' (ht.const_mul_atTop two_pos) (Θ := fun (d : (ι₁ × ι₂) × (ι₁ × ι₂)) n κ => t n * ((pairLasers M₁ M₂).energy d.1 κ + (pairLasers M₁ M₂).energy d.2 κ))
    (fun d n => ((kin d.1).add (kin d.2)).mul (t n)) (fun _ => ht.atTop_mul_const (by positivity)) cw (fun d η κ => by
      have k := (fly.tendsto ht d.1 η κ two_pos).add (fly.tendsto ht d.2 η κ two_pos)
      rw [inner_smul_right, inner_add_right, mul_add, one_div]
      exact k.congr fun n => by ring) tV (fun d => Pi.single d.2 (mult (fun κ => W d.1 σ κ d.2 d.1) (f d.1))) (fun n => (plain n).split) (by simpa only [T0'] using mid) hε
  exact tendsto_forced_pulse F S' (oneByOne_pair n₁ n₂) (ht.const_mul_atTop two_pos) hρ (fun n => (plain n).split) small2 (fun n => (forced n).split) p3

end Whole

end PhyslibColdAtoms.Scattering
