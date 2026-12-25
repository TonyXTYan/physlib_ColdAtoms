/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderFlight

/-!
# What the other rungs cost a pair after both pulses

## Overview

The mirror pulse sends some atoms astray, and the splitting pulse, a long flight later, sends some more astray and acts on the first ones. This file compares the pair on its ladders with the pair in `AtomPlaces`,
whose pulses reach only two states. The quiet lasers of `LadderBeam` are the step between them: their two states are exactly those of `AtomPlaces`.

## Key results

* `FlyingAtom.Careful` : pulses that are gentle against the recoil frequency. `X` bounds the amplitude that one pulse sends astray, and `K` the largest strength times the duration.
* `eventually_quiet_le` : how many atoms quiet lasers send to each pair of rungs, at all times of both pulses.
* `eventually_ladder_close` : **the amplitudes in the two states change by at most `544 K X` times their size**, long after the collision and for any number of rungs.
* `exists_ladderFlight`, `LadderFlight.unique` : every start has exactly one flight.

## Hypotheses

Atoms with a Doppler shift of at most the recoil frequency, and pairs that start in the two states of each atom. The number `544` is far from the best.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

/-- **Pulses that are gentle against the recoil frequency.** `B` is the largest strength of the beams, `X` bounds the amplitude that goes astray in one pulse, and `K` the
largest strength of a pulse times its duration. -/
structure FlyingAtom.Careful (A : FlyingAtom) (rung : ρ₁ → ℤ) (B X K : ℝ) : Prop where
  inj : Function.Injective rung
  ne : ∀ q, rung q ≠ 0 ∧ rung q ≠ 1
  mirror_le : ∀ κ, A.mirrorBeam.strength κ ≤ B
  split_le : ∀ κ, A.splitBeam.strength κ ≤ B
  mirror : ∃ m m', Gentle A.mirror m m' ∧ spill A.mirror B A.recoil m m' ≤ X ∧ B * (m * A.mirror.duration) ≤ K
  split : ∃ m m', Gentle A.split m m' ∧ spill A.split B A.recoil m m' ≤ X ∧ B * (m * A.split.duration) ≤ K

lemma Gentle.nonneg {P : PulseShape} {m m' : ℝ} (h : Gentle P m m') : 0 ≤ m := (P.nonneg 0).trans (h.le 0 ⟨le_rfl, P.duration_nonneg⟩)

omit [Fintype ρ₁] [DecidableEq ρ₁] in
lemma switched_quiet {S : Type*} {L : Lasers (Fin 2 ⊕ ρ₁) S} (h : Lasers.Switched fun s i j => L.strength i j s) : Lasers.Switched fun s i j => L.quiet.strength i j s :=
  h.map (u := fun F : (Fin 2 ⊕ ρ₁) → (Fin 2 ⊕ ρ₁) → ℂ => fun i (j : Fin 2 ⊕ ρ₁) => Sum.elim (fun _ => F i j) (fun _ => (0 : ℂ)) j) (by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)

omit [Fintype ρ₁] [DecidableEq ρ₁] in
lemma quiet_diagonal {S : Type*} (energy : Fin 2 ⊕ ρ₁ → S → ℝ) (rung : ρ₁ → ℤ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) (i : Fin 2 ⊕ ρ₁) (s : ℝ) :
    (ladder energy rung P s₀ g φ).quiet.strength i i s = 0 := by
  rcases i with i | i
  · simp [Lasers.quiet, ladder, hop_eq_zero]
  · rfl

lemma one_mul_one {α β : Type*} [DecidableEq α] [DecidableEq β] (x y : α × β) : (1 : Matrix α α ℂ) x.1 y.1 * (1 : Matrix β β ℂ) x.2 y.2 = (1 : Matrix (α × β) (α × β) ℂ) x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [Matrix.one_apply_ne hxy]
    rcases eq_or_ne x.1 y.1 with h1 | h1
    · rw [Matrix.one_apply_ne fun h2 => hxy (Prod.ext h1 h2), mul_zero]
    · rw [Matrix.one_apply_ne h1, zero_mul]

omit [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] in
lemma extend_off {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {D : Set (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
    ∀ᵐ κ, κ ∉ D → extend f j κ = 0 := by
  rcases extend_cases f j with ⟨i, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact hf i
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h _ using by rw [h]; rfl

/-- The bounds for the entries of the matrix of a pair. -/
def entry₂ (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (X : ℝ) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ℝ := entry r₁ X i.1 j.1 * entry r₂ X i.2 j.2

lemma sum_entry₂ {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {X : ℝ} (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (i : Fin 2 × Fin 2) :
    ∑ k, entry₂ r₁ r₂ X j k * entry₂ r₁ r₂ X k (rung₂ i) = secondWeight r₁ X j.1 * secondWeight r₂ X j.2 := by
  rw [← sum_entry j.1 i.1, ← sum_entry j.2 i.2, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [entry₂, rung₂]; ring

section Paths

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {X : ℝ} {D : Set S} {f : Fin 2 × Fin 2 → Packet S}

/-- The size of the parts of a pair after one pulse. -/
lemma norm_first_le (X0 : 0 ≤ X) {W : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
    (tW : ∀ c i j, Tame fun κ => W c κ i j) (hW : ∀ c, ∀ κ ∈ D, ∀ i j, ‖W c κ i j‖ ≤ entry₂ r₁ r₂ X i j) (hf : ∀ i, ∀ᵐ κ, κ ∉ D → extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) f i κ = 0)
    {θ : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℝ} (mθ : ∀ b, Measurable (θ b)) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
    ‖branchSum θ (fun c => turned (W c) (Pi.single c (extend f c))) j‖ ≤ 4 * ‖f‖ * (firstWeight r₁ X j.1 * firstWeight r₂ X j.2) := by
  have e0 : ∀ i k, 0 ≤ entry₂ r₁ r₂ X i k := fun i k => mul_nonneg (entry_nonneg X0 _ _) (entry_nonneg X0 _ _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => ?_).trans (sum_extend_le (f := f) (w := fun c => entry₂ r₁ r₂ X j c) (fun i => ?_)
    (mul_nonneg (firstWeight_nonneg X0 _) (firstWeight_nonneg X0 _))))
  · rw [norm_mult_ph (θ := fun κ => -θ c κ) (mθ c).neg]
    refine (congrArg norm (turned_single (W c) c (extend f c) j)).trans_le ?_
    exact norm_mult_le_on (tW c j c) (fun κ hκ => hW c κ hκ j c) (hf c)
  · simp only [entry₂, rung₂, entry_inl]; exact le_rfl

/-- The size of the parts of a pair after two pulses. -/
lemma norm_second_le (X0 : 0 ≤ X) {W : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
    (tW : ∀ c i j, Tame fun κ => W c κ i j) (hW : ∀ c, ∀ κ ∈ D, ∀ i j, ‖W c κ i j‖ ≤ entry₂ r₁ r₂ X i j)
    {W' : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) → S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
    (tW' : ∀ c i j, Tame fun κ => W' c κ i j) (hW' : ∀ c, ∀ κ ∈ D, ∀ i j, ‖W' c κ i j‖ ≤ entry₂ r₁ r₂ X i j) (hf : ∀ i, ∀ᵐ κ, κ ∉ D → extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) f i κ = 0)
    {θ : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) → S → ℝ} (mθ : ∀ b, Measurable (θ b)) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
    ‖∑ c, mult (fun κ => ph (-θ c κ)) (pathPart W W' (extend f) j c)‖ ≤ 4 * ‖f‖ * (secondWeight r₁ X j.1 * secondWeight r₂ X j.2) := by
  have e0 : ∀ i k, 0 ≤ entry₂ r₁ r₂ X i k := fun i k => mul_nonneg (entry_nonneg X0 _ _) (entry_nonneg X0 _ _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun c => (entry₂ r₁ r₂ X j c.2 * entry₂ r₁ r₂ X c.2 c.1) * ‖extend f c.1‖) fun c _ => ?_).trans ?_)
  · rw [norm_mult_ph (θ := fun κ => -θ c κ) (mθ c).neg, pathPart, mul_assoc]
    exact (norm_mult_le_on (tW' c j c.2) (fun κ hκ => hW' c κ hκ j c.2) (mult_off (tW c.1 c.2 c.1) (hf c.1))).trans
      (mul_le_mul_of_nonneg_left (norm_mult_le_on (tW c.1 c.2 c.1) (fun κ hκ => hW c.1 κ hκ c.2 c.1) (hf c.1)) (e0 _ _))
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul]
    exact sum_extend_le (f := f) (w := fun c => ∑ k, entry₂ r₁ r₂ X j k * entry₂ r₁ r₂ X k c) (fun i => (sum_entry₂ j i).le) (mul_nonneg (secondWeight_nonneg X0 _) (secondWeight_nonneg X0 _))

end Paths

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
lemma norm_extend_sub_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (x f : Fin 2 × Fin 2 → Packet S)
    {θ' : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℂ} {θ : Fin 2 × Fin 2 → S → ℂ} (e : ∀ i, θ' (rung₂ i) = θ i) :
    ‖extend x - fun j => mult (θ' j) (extend f j)‖ ≤ ‖x - fun i => mult (θ i) (f i)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rw [Pi.sub_apply]
  rcases extend_cases f j with ⟨i, rfl, e1⟩ | ⟨hj, e1⟩
  · have e2 : extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) x (rung₂ i) = x i := rfl
    rw [e1, e2, e]
    exact norm_le_pi_norm (x - fun i => mult (θ i) (f i)) i
  · rcases extend_cases x j with ⟨i, hi, -⟩ | ⟨-, e'⟩
    · exact absurd hi (hj i)
    · rw [e1, e', map_zero, sub_zero, norm_zero]; exact norm_nonneg _

section Bounds

variable {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- All four pairs of lasers are regular, with the same bounds. -/
lemma ladders_regular (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (φ₁ φ₂ : ℝ) : ∃ M, 0 ≤ M ∧
    ((pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).Regular M B ∧ (pairLasers (A₁.splitLadder r₁ φ₁) (A₂.splitLadder r₂ φ₂)).Regular M B) ∧
      (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).Regular M B ∧ (pairLasers (A₁.splitLadder r₁ φ₁).quiet (A₂.splitLadder r₂ φ₂).quiet).Regular M B := by
  obtain ⟨a1, a1', q1⟩ := ladder_regular (rung := r₁) (P := A₁.mirror) (s₀ := 0) (φ := A₁.χ) (A₁.continuous_rungEnergy r₁) A₁.continuous_mirrorProfile A₁.mirrorProfile_nonneg (B := B)
    (fun v => c₁.mirror_le _)
  obtain ⟨a2, a2', q2⟩ := ladder_regular (rung := r₂) (P := A₂.mirror) (s₀ := 0) (φ := A₂.χ) (A₂.continuous_rungEnergy r₂) A₂.continuous_mirrorProfile A₂.mirrorProfile_nonneg (B := B)
    (fun v => c₂.mirror_le _)
  obtain ⟨a3, a3', q3⟩ := ladder_regular (rung := r₁) (P := A₁.split) (s₀ := A₁.mirror.duration + A₁.delay) (φ := φ₁ + A₁.freq * A₁.delay) (A₁.continuous_rungEnergy r₁)
    A₁.continuous_splitProfile A₁.splitProfile_nonneg (B := B) (fun v => c₁.split_le _)
  obtain ⟨a4, a4', q4⟩ := ladder_regular (rung := r₂) (P := A₂.split) (s₀ := A₂.mirror.duration + A₂.delay) (φ := φ₂ + A₂.freq * A₂.delay) (A₂.continuous_rungEnergy r₂)
    A₂.continuous_splitProfile A₂.splitProfile_nonneg (B := B) (fun v => c₂.split_le _)
  have M0 : 0 ≤ a1 + a2 + a3 + a4 := by positivity
  exact ⟨a1 + a2 + a3 + a4, M0, ⟨pairLasers_regular M0 (q1.mono (by linarith) le_rfl) (q2.mono (by linarith) le_rfl),
    pairLasers_regular M0 (q3.mono (by linarith) le_rfl) (q4.mono (by linarith) le_rfl)⟩,
    pairLasers_regular M0 ((q1.quiet a1').mono (by linarith) le_rfl) ((q2.quiet a2').mono (by linarith) le_rfl),
    pairLasers_regular M0 ((q3.quiet a3').mono (by linarith) le_rfl) ((q4.quiet a4').mono (by linarith) le_rfl)⟩

/-- **How many atoms quiet lasers send to each pair of rungs**, at all times of both pulses, long after the collision. -/
theorem eventually_quiet_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil) (X0 : 0 ≤ X) {D : Set (Both Space3 Space3)}
    (hD : ∀ κ ∈ D, |A₁.detuning κ.fst| ≤ A₁.recoil ∧ |A₂.detuning κ.snd| ≤ A₂.recoil) {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
    (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
    (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ') (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {a b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (ha : ∀ n, (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).Moves (t n) 0 σ (a n))
    (hb : ∀ n, (pairLasers (A₁.splitLadder r₁ φ₁).quiet (A₂.splitLadder r₂ φ₂).quiet).Moves (2 * t n) ρ₀ ρ' (b n))
    (flight : ∀ n j, b n ρ₀ j = mult (fun κ => ph (-(t n * (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ))) (a n σ j))
    (start : Tendsto (fun n => ‖a n 0 - fun j => mult (fun κ => ph (-(t n * (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ))) (extend f j)‖) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n in atTop, (∀ s ∈ Icc 0 σ, ∀ j, ‖a n s j‖ ≤ 4 * ‖f‖ * (firstWeight r₁ X j.1 * firstWeight r₂ X j.2) + θ) ∧
      ∀ s ∈ Icc ρ₀ ρ', ∀ j, ‖b n s j‖ ≤ 4 * ‖f‖ * (secondWeight r₁ X j.1 * secondWeight r₂ X j.2) + θ := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans h₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg]
  have B0 : 0 ≤ B := (A₁.mirrorBeam.nonneg 0).trans (c₁.mirror_le 0)
  obtain ⟨mm₁, mm₁', gm₁, xm₁, -⟩ := c₁.mirror
  obtain ⟨mm₂, mm₂', gm₂, xm₂, -⟩ := c₂.mirror
  obtain ⟨ms₁, ms₁', gs₁, xs₁, -⟩ := c₁.split
  obtain ⟨ms₂, ms₂', gs₂, xs₂, -⟩ := c₂.split
  obtain ⟨M, M0, -, R1, R2⟩ := ladders_regular c₁ c₂ φ₁ φ₂
  have fly := pairLasers_flies (A₁.ladder_flies r₁) (A₂.ladder_flies r₂)
  obtain ⟨W, hW⟩ : ∃ W : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℝ → Both Space3 Space3 → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ, W = fun c s κ =>
      Matrix.of fun i j => A₁.mirrorSpread r₁ σ c.1 s κ.fst i.1 j.1 * A₂.mirrorSpread r₂ σ c.2 s κ.snd i.2 j.2 := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) → ℝ → Both Space3 Space3 →
      Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ, W' = fun c s κ =>
      Matrix.of fun i j => A₁.splitSpread r₁ φ₁ ρ₀ ρ' (c.1.1, c.2.1) s κ.fst i.1 j.1 * A₂.splitSpread r₂ φ₂ ρ₀ ρ' (c.1.2, c.2.2) s κ.snd i.2 j.2 := ⟨_, rfl⟩
  have T1 : ∀ c, (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).Turns (fun κ => WithLp.toLp 2 (A₁.rungVelocity r₁ c.1 κ.fst, A₂.rungVelocity r₂ c.2 κ.snd)) 0 σ (W c) :=
    fun c => by rw [hW]; exact pairLasers_turns (A₁.mirrorSpread_turns r₁ c₁.mirror_le T0 c.1) (A₂.mirrorSpread_turns r₂ c₂.mirror_le T0 c.2) (quiet_diagonal _ _ _ _ _ _) (quiet_diagonal _ _ _ _ _ _)
  have T2 : ∀ c : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), (pairLasers (A₁.splitLadder r₁ φ₁).quiet (A₂.splitLadder r₂ φ₂).quiet).Turns (fun κ => (1 / 2 : ℝ) •
      ((WithLp.toLp 2 (A₁.rungVelocity r₁ c.1.1 κ.fst, A₂.rungVelocity r₂ c.1.2 κ.snd) : Both Space3 Space3) + WithLp.toLp 2 (A₁.rungVelocity r₁ c.2.1 κ.fst, A₂.rungVelocity r₂ c.2.2 κ.snd)))
      ρ₀ ρ' (W' c) := fun c => by
    rw [hW']
    exact pairLasers_turns (A₁.splitSpread_turns r₁ c₁.split_le φ₁ R0 (c.1.1, c.2.1)) (A₂.splitSpread_turns r₂ c₂.split_le φ₂ R0 (c.1.2, c.2.2)) (quiet_diagonal _ _ _ _ _ _) (quiet_diagonal _ _ _ _ _ _)
  have eW : ∀ c s κ x y, W c s κ x y = A₁.mirrorSpread r₁ σ c.1 s κ.fst x.1 y.1 * A₂.mirrorSpread r₂ σ c.2 s κ.snd x.2 y.2 := fun c s κ x y => by rw [hW]; rfl
  have eW' : ∀ c s κ x y, W' c s κ x y = A₁.splitSpread r₁ φ₁ ρ₀ ρ' (c.1.1, c.2.1) s κ.fst x.1 y.1 * A₂.splitSpread r₂ φ₂ ρ₀ ρ' (c.1.2, c.2.2) s κ.snd x.2 y.2 := fun c s κ x y => by
    rw [hW']; rfl
  have W0 : ∀ c κ, W c 0 κ = 1 := fun c κ => by
    ext x y
    rw [eW, FlyingAtom.mirrorSpread, FlyingAtom.mirrorSpread, Lasers.spread_start fun κ => beamMatrix_start _ le_rfl κ,
      Lasers.spread_start fun κ => beamMatrix_start _ le_rfl κ, one_mul_one]
  have W0' : ∀ c κ, W' c ρ₀ κ = 1 := fun c κ => by
    ext x y
    rw [eW', FlyingAtom.splitSpread, FlyingAtom.splitSpread, Lasers.spread_start fun κ => beamMatrix_start _ j₁ κ,
      Lasers.spread_start fun κ => beamMatrix_start _ j₂ κ, one_mul_one]
  -- the entries
  have b1 : ∀ s ∈ Icc 0 σ, ∀ c, ∀ κ ∈ D, ∀ i j, ‖W c s κ i j‖ ≤ entry₂ r₁ r₂ X i j := fun s hs c κ hκ i j => by
    rw [eW, norm_mul, entry₂]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (entry_nonneg X0 _ _)
    · exact norm_spread_le gm₁ (A₁.continuous_rungEnergy r₁) A₁.continuous_mirrorProfile A₁.mirrorProfile_nonneg (fun v => c₁.mirror_le _) (A₁.continuous_rungVelocity r₁ c.1) le_rfl
        (by linarith) R₁ c₁.ne (fun q a => A₁.recoil_le_gap r₁ (c₁.ne q) (hD κ hκ).1 _ a) xm₁ X0 hs i.1 j.1
    · exact norm_spread_le gm₂ (A₂.continuous_rungEnergy r₂) A₂.continuous_mirrorProfile A₂.mirrorProfile_nonneg (fun v => c₂.mirror_le _) (A₂.continuous_rungVelocity r₂ c.2) le_rfl
        (by linarith) R₂ c₂.ne (fun q a => A₂.recoil_le_gap r₂ (c₂.ne q) (hD κ hκ).2 _ a) xm₂ X0 hs i.2 j.2
  have b2 : ∀ s ∈ Icc ρ₀ ρ', ∀ c, ∀ κ ∈ D, ∀ i j, ‖W' c s κ i j‖ ≤ entry₂ r₁ r₂ X i j := fun s hs c κ hκ i j => by
    rw [eW', norm_mul, entry₂]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (entry_nonneg X0 _ _)
    · exact norm_spread_le gs₁ (A₁.continuous_rungEnergy r₁) A₁.continuous_splitProfile A₁.splitProfile_nonneg (fun v => c₁.split_le _)
        (((A₁.continuous_rungVelocity r₁ c.1.1).add (A₁.continuous_rungVelocity r₁ c.2.1)).const_smul (1 / 2 : ℝ)) j₁
        k₁ R₁ c₁.ne (fun q a => A₁.recoil_le_gap r₁ (c₁.ne q) (hD κ hκ).1 _ a) xs₁ X0 hs i.1 j.1
    · exact norm_spread_le gs₂ (A₂.continuous_rungEnergy r₂) A₂.continuous_splitProfile A₂.splitProfile_nonneg (fun v => c₂.split_le _)
        (((A₂.continuous_rungVelocity r₂ c.1.2).add (A₂.continuous_rungVelocity r₂ c.2.2)).const_smul (1 / 2 : ℝ)) j₂
        k₂ R₂ c₂.ne (fun q a => A₂.recoil_le_gap r₂ (c₂.ne q) (hD κ hκ).2 _ a) xs₂ X0 hs i.2 j.2
  have off := extend_off (ρ₁ := ρ₁) (ρ₂ := ρ₂) hf
  have mE := fun i => (R1.energy i).measurable
  have hσ : σ ∈ Icc 0 σ := ⟨T0, le_rfl⟩
  have one : ∀ c F, turned (W c 0) F = F := fun c F => by rw [show W c 0 = fun _ => 1 from funext (W0 c)]; exact turned_one F
  have e1 := Lasers.Moves.eventually_branches R1 M0 ht (Θ := fun j n κ => t n * (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ) (fun j n => (mE j).const_mul _) fly.meas
    (fun j η κ => by simpa using fly.tendsto ht j η κ one_pos) T1 (fun j => Pi.single j (extend f j)) ha (start.congr fun n => by
      congr 2; funext i
      simp only [branchSum, one]
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]) hθ
  have e2 := eventually_two_pulses M0 R1 R2 fly ht T0 T1 W0 T2 W0' (extend f) ha start hb flight hθ
  filter_upwards [e1, e2] with n h1 h2
  refine ⟨fun s hs j => ?_, fun s hs j => ?_⟩
  · have k1 := (norm_le_pi_norm _ j).trans (h1 s hs).le
    have k2 := norm_first_le X0 (θ := fun j κ => t n * (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ) (fun c i j => (T1 c).tame hs i j) (b1 s hs) off
      (fun j => (mE j).const_mul _) j
    have k3 := norm_le_norm_add_norm_sub' (a n s j) (branchSum (fun j κ => t n * (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ) (fun c => turned (W c s) (Pi.single c (extend f c))) j)
    rw [Pi.sub_apply] at k1
    linarith
  · have k1 := (norm_le_pi_norm _ j).trans (h2 s hs).le
    have k2 := norm_second_le X0 (θ := fun c κ => t n * ((pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy c.1 κ +
      (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy c.2 κ)) (fun c i j => (T1 c).tame hσ i j) (b1 σ hσ) (fun c i j => (T2 c).tame hs i j) (b2 s hs) off
      (fun c => ((mE c.1).add (mE c.2)).const_mul _) j
    rw [Pi.sub_apply] at k1
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add k2 k1)

omit [Fintype ρ₁] [Fintype ρ₂] in
lemma quiet_energy (i : Fin 2 × Fin 2) : (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy (rung₂ i) = (pairMirror A₁ A₂).energy i := by
  funext κ
  change A₁.rungEnergy r₁ (.inl i.1) κ.fst + A₂.rungEnergy r₂ (.inl i.2) κ.snd = _
  rw [A₁.rungEnergy_inl, A₂.rungEnergy_inl]; rfl

/-- **Every flight of the two states is part of a flight with quiet lasers.** -/
theorem exists_quiet_flight (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {t σ ρ₀ ρ' φ₁ φ₂ : ℝ} (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {a₂ b₂ : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h' : PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂) : ∃ a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3),
      (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).Moves t 0 σ a' ∧
      (pairLasers (A₁.splitLadder r₁ φ₁).quiet (A₂.splitLadder r₂ φ₂).quiet).Moves (2 * t) ρ₀ ρ' b' ∧ a' 0 = extend (a₂ 0) ∧
      (∀ j, b' ρ₀ j = mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ))) (a' σ j)) ∧ ∀ i, b' ρ' (rung₂ i) = b₂ ρ' i := by
  obtain ⟨_, _, -, Q1, Q2⟩ := ladders_regular c₁ c₂ φ₁ φ₂
  obtain ⟨a', ha', a0⟩ := Lasers.solvable Q1 (switched_pair (switched_quiet switched_ladder) (switched_quiet switched_ladder)) t T0 (extend (a₂ 0))
  obtain ⟨b', hb', b0⟩ := Lasers.solvable Q2 (switched_pair (switched_quiet switched_ladder) (switched_quiet switched_ladder)) (2 * t) R0
    (fun j => mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ))) (a' σ j))
  have b0' := fun j => congrFun b0 j
  refine ⟨a', b', ha', hb', a0, b0', fun i => ?_⟩
  have w1 := quiet_restrict ha'
  have w2 := quiet_restrict hb'
  rw [A₁.mirrorLadder_two, A₂.mirrorLadder_two] at w1
  rw [A₁.splitLadder_two, A₂.splitLadder_two] at w2
  have w : PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ (fun s i => a' s (rung₂ i)) (fun s i => b' s (rung₂ i)) := ⟨w1, w2, fun i => by
    rw [b0' (rung₂ i), quiet_energy]⟩
  exact congrFun ((w.unique (B := B) (fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩) T0 h' (funext fun i => by rw [a0]; rfl)).2 ρ' ⟨R0, le_rfl⟩) i

/-- **What the other rungs cost a pair.** `b` are the amplitudes on the whole ladders after both pulses, and `b₂` those of an atom with only the two states. In the two states of each atom they differ by
at most `544 K X` times the size of the amplitudes, long after the collision and for any number of rungs. -/
theorem eventually_ladder_close (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil) (X0 : 0 ≤ X) (X1 : X ≤ 1) {D : Set (Both Space3 Space3)}
    (hD : ∀ κ ∈ D, |A₁.detuning κ.fst| ≤ A₁.recoil ∧ |A₂.detuning κ.snd| ≤ A₂.recoil) {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
    (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
    (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ') (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {a b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : ∀ n, LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n))
    {a₂ b₂ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h' : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)) (same : ∀ n, a n 0 = extend (a₂ n 0))
    (start : Tendsto (fun n => ‖a₂ n 0 - fun i => mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i)‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, ‖b n ρ' (rung₂ i) - b₂ n ρ' i‖ ≤ 544 * (K * X) * ‖f‖ + ε := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans h₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg]
  have B0 : 0 ≤ B := (A₁.mirrorBeam.nonneg 0).trans (c₁.mirror_le 0)
  obtain ⟨mm₁, mm₁', gm₁, -, em₁⟩ := c₁.mirror
  obtain ⟨mm₂, mm₂', gm₂, -, em₂⟩ := c₂.mirror
  obtain ⟨ms₁, ms₁', gs₁, -, es₁⟩ := c₁.split
  obtain ⟨ms₂, ms₂', gs₂, -, es₂⟩ := c₂.split
  have K0 : 0 ≤ K := le_trans (mul_nonneg B0 (mul_nonneg gm₁.nonneg A₁.mirror.duration_nonneg)) em₁
  obtain ⟨_, _, ⟨P1, P2⟩, -⟩ := ladders_regular c₁ c₂ φ₁ φ₂
  choose a' b' ha' hb' a0 b0 two using fun n => exists_quiet_flight c₁ c₂ T0 R0 (h' n)
  have start' : Tendsto (fun n => ‖a' n 0 - fun j => mult (fun κ => ph (-(t n * (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ))) (extend f j)‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => by
      rw [a0]
      exact norm_extend_sub_le (a₂ n 0) f (fun i => by funext κ; rw [quiet_energy])) start
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨θ, hθ, hθε⟩ : ∃ θ > 0, 4 * K * c * θ ≤ ε := ⟨ε / (4 * K * c + 1), by positivity, by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith⟩
  filter_upwards [eventually_quiet_le c₁ c₂ R₁ R₂ X0 hD h₁ h₂ j₁ j₂ k₁ k₂ hf ht ha' hb' b0 start' hθ] with n hn i
  obtain ⟨v1, v2, v3, v4⟩ := sum_weights X0 X1 c₁.inj
  obtain ⟨u1, u2, u3, u4⟩ := sum_weights X0 X1 c₂.inj
  have N0 : 0 ≤ 4 * ‖f‖ := by positivity
  have s1 := ladder_pulse_le (ladder_hermitian (energy := A₁.rungEnergy r₁) (rung := r₁) (P := A₁.mirror) (s₀ := 0) (g := A₁.mirrorProfile) (φ := A₁.χ))
    (ladder_hermitian (energy := A₂.rungEnergy r₂) (rung := r₂) (P := A₂.mirror) (s₀ := 0) (g := A₂.mirrorProfile) (φ := A₂.χ)) gm₁.nonneg gm₂.nonneg
    (sum_quiet_le (rungs_injective c₁.inj c₁.ne) gm₁ 0 _ _) (sum_quiet_le (rungs_injective c₂.inj c₂.ne) gm₂ 0 _ _) B0 P1 T0 (h n).mirror (ha' n) (by positivity) (by norm_num) N0
    v1 u1 v2 u2 (firstWeight_nonneg X0) hn.1 hθ.le
  have s2 := ladder_pulse_le (ladder_hermitian (energy := A₁.rungEnergy r₁) (rung := r₁) (P := A₁.split) (s₀ := A₁.mirror.duration + A₁.delay) (g := A₁.splitProfile) (φ := φ₁ + A₁.freq * A₁.delay))
    (ladder_hermitian (energy := A₂.rungEnergy r₂) (rung := r₂) (P := A₂.split) (s₀ := A₂.mirror.duration + A₂.delay) (g := A₂.splitProfile) (φ := φ₂ + A₂.freq * A₂.delay)) gs₁.nonneg gs₂.nonneg
    (sum_quiet_le (rungs_injective c₁.inj c₁.ne) gs₁ _ _ _) (sum_quiet_le (rungs_injective c₂.inj c₂.ne) gs₂ _ _ _) B0 P2 R0 (h n).split (hb' n) (by positivity) (by norm_num) N0
    v3 u3 v4 u4 (secondWeight_nonneg X0) hn.2 hθ.le
  have z1 : sizeOf₂ (a n 0 - a' n 0) = 0 := by rw [a0, same, sub_self]; simp [sizeOf₂]
  have z2 : sizeOf₂ (b n ρ₀ - b' n ρ₀) = sizeOf₂ (a n σ - a' n σ) := by
    refine Eq.trans ?_ (sizeOf₂_phase (θ := fun j κ => -(t n * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy j κ)) (fun j => ((P1.energy j).measurable.const_mul _).neg) _)
    congr 1; funext j
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, (h n).flight, b0]; rfl
  rw [← two n i]
  refine (norm_le_sizeOf₂ (b n ρ' - b' n ρ') (rung₂ i)).trans ?_
  rw [z1, zero_add, ← hc] at s1
  rw [z2, ← hc] at s2
  have g1 : B * (mm₁ * A₁.mirror.duration + mm₂ * A₂.mirror.duration) ≤ 2 * K := by linarith
  have g2 : B * (ms₁ * A₁.split.duration + ms₂ * A₂.split.duration) ≤ 2 * K := by linarith
  have l1 := mul_le_mul_of_nonneg_right g1 (show 0 ≤ 4 * ‖f‖ * (2 * X * 4) + c * θ by positivity)
  have l2 := mul_le_mul_of_nonneg_right g2 (show 0 ≤ 4 * ‖f‖ * (6 * X * 10) + c * θ by positivity)
  linarith

/-- **Every start has a flight through the pulses on the whole ladders.** -/
theorem exists_ladderFlight (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (t : ℝ) {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (φ₁ φ₂ : ℝ)
    (x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : ∃ a b, LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a b ∧ a 0 = x := by
  obtain ⟨_, _, ⟨P1, P2⟩, -⟩ := ladders_regular c₁ c₂ φ₁ φ₂
  obtain ⟨a, ha, a0⟩ := Lasers.solvable P1 (switched_pair switched_ladder switched_ladder) t hσ x
  obtain ⟨b, hb, b0⟩ := Lasers.solvable P2 (switched_pair switched_ladder switched_ladder) (2 * t) hρ
    (fun n => mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy n κ))) (a σ n))
  exact ⟨a, b, ⟨ha, hb, fun n => congrFun b0 n⟩, a0⟩

/-- **It has only one.** -/
theorem LadderFlight.unique (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {t σ ρ₀ ρ' φ₁ φ₂ : ℝ} (hσ : 0 ≤ σ)
    {a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a b)
    (h' : LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b') (h0 : a 0 = a' 0) : (∀ s ∈ Icc 0 σ, a s = a' s) ∧ ∀ s ∈ Icc ρ₀ ρ', b s = b' s := by
  obtain ⟨M, M0, ⟨P1, P2⟩, -⟩ := ladders_regular c₁ c₂ φ₁ φ₂
  have k := h.mirror.unique P1 M0 h'.mirror h0
  refine ⟨k, h.split.unique P2 M0 h'.split (funext fun n => ?_)⟩
  rw [h.flight, h'.flight, k σ ⟨hσ, le_rfl⟩]

end Bounds

end PhyslibColdAtoms.Scattering
