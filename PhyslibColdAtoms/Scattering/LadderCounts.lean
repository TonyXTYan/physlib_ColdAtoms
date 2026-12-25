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
* `eventually_quiet_le` : how many atoms quiet lasers send astray, at all times of both pulses.
* `eventually_ladder_close` : **the amplitudes in the two states change by at most the part `30 K X (1 + 2X)` of their size**, long after the collision and for any number of rungs.
* `eventually_ladder_close_all` : on all rungs together they change by at most the part `(30 K + 20) X (1 + 2X)`.
* `exists_ladderFlight`, `LadderFlight.unique` : every start has exactly one flight.

## Hypotheses

Atoms with a Doppler shift of at most the recoil frequency, and pairs that start in the two states of each atom. The number `30` isn't the best. Three things make it larger
than needed: the parts of a pair at different places are added up as if they interfered, a stray atom acts back as if its push never changed its sign, and the four parts of the start are added up in the same way.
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

/-- The matrix of a pair, one quiet pulse for each of its atoms. -/
def QuietPair (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (X : ℝ) (W : Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ) : Prop :=
  ∃ U₁ U₂, QuietMatrix r₁ X U₁ ∧ QuietMatrix r₂ X U₂ ∧ ∀ i j, W i j = U₁ i.1 j.1 * U₂ i.2 j.2

section Weights

variable {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {X : ℝ} {χ₁ w₁ : Fin 2 ⊕ ρ₁ → ℝ} {χ₂ w₂ : Fin 2 ⊕ ρ₂ → ℝ} {α₁ β₁ α₂ β₂ : ℝ}

/-- One pulse on a pair. -/
lemma sum_one_le (h₁ : Weighs r₁ X χ₁ w₁ α₁ β₁) (h₂ : Weighs r₂ X χ₂ w₂ α₂ β₂) {W : Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ} (hW : QuietPair r₁ r₂ X W)
    (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ∑ j, (χ₁ j.1 * χ₂ j.2) ^ 2 * ‖W j b‖ ^ 2 ≤ (w₁ b.1 * w₂ b.2) ^ 2 := by
  obtain ⟨U₁, U₂, q₁, q₂, e⟩ := hW
  calc _ = (∑ j, χ₁ j ^ 2 * ‖U₁ j b.1‖ ^ 2) * ∑ j, χ₂ j ^ 2 * ‖U₂ j b.2‖ ^ 2 := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [e, norm_mul]; ring
    _ ≤ w₁ b.1 ^ 2 * w₂ b.2 ^ 2 := mul_le_mul (h₁.one q₁ _) (h₂.one q₂ _) (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
    _ = _ := by ring

/-- Two pulses on a pair, with any phases for the ways between them. -/
lemma sum_two_pulses_le (h₁ : Weighs r₁ X χ₁ w₁ α₁ β₁) (h₂ : Weighs r₂ X χ₂ w₂ α₂ β₂) {W : Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ} (hW : QuietPair r₁ r₂ X W)
    {W' : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ} (hW' : ∀ k, QuietPair r₁ r₂ X (W' k)) {p : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℂ}
    (hp : ∀ k, ‖p k‖ = 1) (i : Fin 2 × Fin 2) : ∑ j, (χ₁ j.1 * χ₂ j.2) ^ 2 * ‖∑ k, p k * (W' k j k * W k (rung₂ i))‖ ^ 2 ≤ (β₁ * β₂) ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), v = fun k => WithLp.toLp 2 fun j => ((χ₁ j.1 * χ₂ j.2 : ℝ) : ℂ) * (p k * (W' k j k * W k (rung₂ i))) := ⟨_, rfl⟩
  have e1 : ∑ j, (χ₁ j.1 * χ₂ j.2) ^ 2 * ‖∑ k, p k * (W' k j k * W k (rung₂ i))‖ ^ 2 = ‖∑ k, v k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv, ← WithLp.toLp_sum]
    simp only [Finset.sum_apply]
    rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow |χ₁ j.1 * χ₂ j.2|, sq_abs]
  have e2 : ∀ k, ‖v k‖ ≤ ‖W k (rung₂ i)‖ * (w₁ k.1 * w₂ k.2) := fun k => by
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (mul_nonneg (h₁.nonneg _) (h₂.nonneg _)))
    rw [EuclideanSpace.norm_sq_eq, mul_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sum_one_le h₁ h₂ (hW' k) k) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv]
    simp only [norm_mul, hp, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  obtain ⟨U₁, U₂, q₁, q₂, e⟩ := hW
  rw [e1]
  refine pow_le_pow_left₀ (norm_nonneg _) (((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => e2 k)).trans ?_) 2
  calc _ = (∑ k, ‖U₁ k (.inl i.1)‖ * w₁ k) * ∑ k, ‖U₂ k (.inl i.2)‖ * w₂ k := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [e, norm_mul, rung₂]; ring
    _ ≤ β₁ * β₂ := mul_le_mul (h₁.two q₁ _) (h₂.two q₂ _) (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (h₂.nonneg k))
        ((Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (h₁.nonneg k)).trans (h₁.two q₁ i.1))

end Weights

section Paths

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {X : ℝ} {D : Set S} {f : Fin 2 × Fin 2 → Packet S} {χ₁ w₁ : Fin 2 ⊕ ρ₁ → ℝ} {χ₂ w₂ : Fin 2 ⊕ ρ₂ → ℝ} {α₁ β₁ α₂ β₂ : ℝ}

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- The four parts that start, each with functions of the momentum. -/
lemma sizeOf₂_parts_le {χ : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℝ} {m : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℂ} (hm : ∀ c j, Tame (m c j)) {C : ℝ} (C0 : 0 ≤ C)
    (hC : ∀ i, ∀ κ ∈ D, ∑ j, χ j ^ 2 * ‖m (rung₂ i) j κ‖ ^ 2 ≤ C ^ 2) (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) {a : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet S}
    (ha : ∀ j, a j = ∑ c, mult (m c j) (extend f c)) : sizeOf₂ (weighed χ a) ≤ C * (2 * sizeOf₂ f) := by
  have e : weighed χ a = ∑ c, weighed χ fun j => mult (m c j) (extend f c) := by
    funext j
    rw [Finset.sum_apply]
    simp only [weighed]
    rw [ha, Finset.smul_sum]
  rw [e]
  refine (sizeOf₂_sum_le _ _).trans ((Finset.sum_le_sum (g := fun c => C * ‖extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) f c‖) fun c _ => ?_).trans ?_)
  · rcases extend_cases f c with ⟨i, rfl, h⟩ | ⟨-, h⟩
    · rw [h]; exact sizeOf₂_mult_le (hm _) C0 (hC i) (hf i)
    · rw [h]; simp [weighed, sizeOf₂]
  · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_norm_extend_le f) C0

/-- **A pair after one quiet pulse**, weighed. -/
lemma size_first_le (h₁ : Weighs r₁ X χ₁ w₁ α₁ β₁) (h₂ : Weighs r₂ X χ₂ w₂ α₂ β₂)
    {W : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
    (tW : ∀ c i j, Tame fun κ => W c κ i j) (hW : ∀ c, ∀ κ ∈ D, QuietPair r₁ r₂ X (W c κ)) (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0)
    {θ : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℝ} (mθ : ∀ b, Measurable (θ b)) :
    sizeOf₂ (weighed (fun j => χ₁ j.1 * χ₂ j.2) (branchSum θ fun c => turned (W c) (Pi.single c (extend f c)))) ≤ α₁ * α₂ * (2 * sizeOf₂ f) := by
  have a10 : 0 ≤ α₁ := by rw [← h₁.start 0]; exact h₁.nonneg _
  have a20 : 0 ≤ α₂ := by rw [← h₂.start 0]; exact h₂.nonneg _
  refine sizeOf₂_parts_le (m := fun c j κ => ph (-θ c κ) * W c κ j c) (fun c j => (tame_ph_neg (mθ c)).mul (tW c j c)) (mul_nonneg a10 a20) (fun i κ hκ => ?_) hf fun j => ?_
  · simp only [norm_mul, norm_ph, one_mul]
    refine (sum_one_le h₁ h₂ (hW (rung₂ i) κ hκ) (rung₂ i)).trans_eq ?_
    rw [rung₂, h₁.start, h₂.start]
  · refine Finset.sum_congr rfl fun c _ => ?_
    beta_reduce
    rw [turned_single, mult_mult (tame_ph_neg (mθ c)) (tW c j c)]

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
lemma tame_sum {ι : Type*} (u : Finset ι) {m : ι → S → ℂ} (h : ∀ i, Tame (m i)) : Tame fun κ => ∑ i ∈ u, m i κ := by
  choose C hC using fun i => (h i).bdd
  exact ⟨Finset.measurable_fun_sum _ fun i _ => (h i).meas, ∑ i ∈ u, C i, fun κ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i κ)⟩

lemma sum_mult {ι : Type*} (u : Finset ι) {m : ι → S → ℂ} (h : ∀ i, Tame (m i)) (g : Packet S) : ∑ i ∈ u, mult (m i) g = mult (fun κ => ∑ i ∈ u, m i κ) g := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum u fun i => mult (m i) g, (Filter.eventually_all_finset u).2 fun i _ => coeFn_mult (h i) g, coeFn_mult (tame_sum u h) g] with κ h1 h2 h3
  rw [h1, h3, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => h2 i hi

/-- **A pair after two quiet pulses**, weighed. -/
lemma size_second_le (h₁ : Weighs r₁ X χ₁ w₁ α₁ β₁) (h₂ : Weighs r₂ X χ₂ w₂ α₂ β₂) (b10 : 0 ≤ β₁) (b20 : 0 ≤ β₂)
    {W : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
    (tW : ∀ c i j, Tame fun κ => W c κ i j) (hW : ∀ c, ∀ κ ∈ D, QuietPair r₁ r₂ X (W c κ))
    {W' : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) → S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
    (tW' : ∀ c i j, Tame fun κ => W' c κ i j) (hW' : ∀ c, ∀ κ ∈ D, QuietPair r₁ r₂ X (W' c κ)) (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0)
    {θ : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) → S → ℝ} (mθ : ∀ b, Measurable (θ b)) :
    sizeOf₂ (weighed (fun j => χ₁ j.1 * χ₂ j.2) fun j => ∑ c, mult (fun κ => ph (-θ c κ)) (pathPart W W' (extend f) j c)) ≤ β₁ * β₂ * (2 * sizeOf₂ f) := by
  have t : ∀ c k j, Tame fun κ => ph (-θ (c, k) κ) * (W' (c, k) κ j k * W c κ k c) := fun c k j => (tame_ph_neg (mθ (c, k))).mul ((tW' (c, k) j k).mul (tW c k c))
  refine sizeOf₂_parts_le (m := fun c j κ => ∑ k, ph (-θ (c, k) κ) * (W' (c, k) κ j k * W c κ k c)) (fun c j => tame_sum _ fun k => t c k j) (mul_nonneg b10 b20) (fun i κ hκ => ?_) hf fun j => ?_
  · exact sum_two_pulses_le h₁ h₂ (hW (rung₂ i) κ hκ) (W' := fun k => W' (rung₂ i, k) κ) (fun k => hW' _ κ hκ) (p := fun k => ph (-θ (rung₂ i, k) κ)) (fun k => norm_ph _) i
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_mult _ fun k => t c k j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pathPart, mult_mult (tW' (c, k) j k) (tW c k c), mult_mult (tame_ph_neg (mθ (c, k))) ((tW' (c, k) j k).mul (tW c k c))]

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

/-- **How many atoms quiet lasers send astray**, at all times of both pulses, long after the collision: the amplitude of the pairs with one atom astray is of the order `X`. -/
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
    ∀ᶠ n in atTop, (∀ s ∈ Icc 0 σ, sizeOf₂ (onlyAstray Prod.fst (a n s)) ≤ Real.sqrt 2 * X * Real.sqrt (1 + 2 * X ^ 2) * (2 * sizeOf₂ f) + θ ∧
        sizeOf₂ (onlyAstray Prod.snd (a n s)) ≤ Real.sqrt 2 * X * Real.sqrt (1 + 2 * X ^ 2) * (2 * sizeOf₂ f) + θ) ∧
      ∀ s ∈ Icc ρ₀ ρ', sizeOf₂ (onlyAstray Prod.fst (b n s)) ≤ 4 * X * (Real.sqrt 2 * Real.sqrt (1 + 2 * X ^ 2) + 2 * X) * (2 * sizeOf₂ f) + θ ∧
        sizeOf₂ (onlyAstray Prod.snd (b n s)) ≤ 4 * X * (Real.sqrt 2 * Real.sqrt (1 + 2 * X ^ 2) + 2 * X) * (2 * sizeOf₂ f) + θ := by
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
  have b1 : ∀ s ∈ Icc 0 σ, ∀ c, ∀ κ ∈ D, QuietPair r₁ r₂ X (W c s κ) := fun s hs c κ hκ => by
    refine ⟨_, _, ?_, ?_, eW c s κ⟩
    · exact spread_quiet gm₁ (A₁.continuous_rungEnergy r₁) A₁.continuous_mirrorProfile A₁.mirrorProfile_nonneg (fun v => c₁.mirror_le _) (A₁.continuous_rungVelocity r₁ c.1) le_rfl
        (by linarith) R₁ c₁.ne (fun q a => A₁.recoil_le_gap r₁ (c₁.ne q) (hD κ hκ).1 _ a) xm₁ X0 hs
    · exact spread_quiet gm₂ (A₂.continuous_rungEnergy r₂) A₂.continuous_mirrorProfile A₂.mirrorProfile_nonneg (fun v => c₂.mirror_le _) (A₂.continuous_rungVelocity r₂ c.2) le_rfl
        (by linarith) R₂ c₂.ne (fun q a => A₂.recoil_le_gap r₂ (c₂.ne q) (hD κ hκ).2 _ a) xm₂ X0 hs
  have b2 : ∀ s ∈ Icc ρ₀ ρ', ∀ c, ∀ κ ∈ D, QuietPair r₁ r₂ X (W' c s κ) := fun s hs c κ hκ => by
    refine ⟨_, _, ?_, ?_, eW' c s κ⟩
    · exact spread_quiet gs₁ (A₁.continuous_rungEnergy r₁) A₁.continuous_splitProfile A₁.splitProfile_nonneg (fun v => c₁.split_le _)
        (((A₁.continuous_rungVelocity r₁ c.1.1).add (A₁.continuous_rungVelocity r₁ c.2.1)).const_smul (1 / 2 : ℝ)) j₁
        k₁ R₁ c₁.ne (fun q a => A₁.recoil_le_gap r₁ (c₁.ne q) (hD κ hκ).1 _ a) xs₁ X0 hs
    · exact spread_quiet gs₂ (A₂.continuous_rungEnergy r₂) A₂.continuous_splitProfile A₂.splitProfile_nonneg (fun v => c₂.split_le _)
        (((A₂.continuous_rungVelocity r₂ c.1.2).add (A₂.continuous_rungVelocity r₂ c.2.2)).const_smul (1 / 2 : ℝ)) j₂
        k₂ R₂ c₂.ne (fun q a => A₂.recoil_le_gap r₂ (c₂.ne q) (hD κ hκ).2 _ a) xs₂ X0 hs
  have mE := fun i => (R1.energy i).measurable
  have hσ : σ ∈ Icc 0 σ := ⟨T0, le_rfl⟩
  have one : ∀ c F, turned (W c 0) F = F := fun c F => by rw [show W c 0 = fun _ => 1 from funext (W0 c)]; exact turned_one F
  obtain ⟨ε, hε, hεθ⟩ : ∃ ε > 0, Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) * ε ≤ θ := ⟨θ / (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) + 1), by positivity, by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith⟩
  -- small changes are small with any weights up to one
  have near : ∀ {χ : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℝ}, (∀ j, 0 ≤ χ j ∧ χ j ≤ 1) → ∀ {x y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, ‖x - y‖ < ε →
      sizeOf₂ (weighed χ x) ≤ sizeOf₂ (weighed χ y) + θ := fun {χ} hχ {x y} h => by
    have e : weighed χ x = weighed χ y + weighed χ (x - y) := by funext j; simp only [weighed, Pi.add_apply, Pi.sub_apply, smul_sub]; abel
    rw [e]
    refine (sizeOf₂_add_le _ _).trans (add_le_add_right ((sizeOf₂_le_sum _).trans ((Finset.sum_le_sum (g := fun _ => ε) fun j _ => ?_).trans ?_)) _)
    · rw [weighed, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ j).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ j).2).trans ((norm_le_pi_norm _ j).trans h.le)
    · simpa using hεθ
  have w1 : ∀ x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), onlyAstray Prod.fst x = weighed (fun j => astray j.1 * (1 : Fin 2 ⊕ ρ₂ → ℝ) j.2) x := fun x => by
    funext j; simp [onlyAstray, weighed]
  have w2 : ∀ x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), onlyAstray Prod.snd x = weighed (fun j => (1 : Fin 2 ⊕ ρ₁ → ℝ) j.1 * astray j.2) x := fun x => by
    funext j; simp [onlyAstray, weighed]
  have u1 : ∀ j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂), 0 ≤ astray j.1 * (1 : Fin 2 ⊕ ρ₂ → ℝ) j.2 ∧ astray j.1 * (1 : Fin 2 ⊕ ρ₂ → ℝ) j.2 ≤ 1 := fun j => by simpa using astray_mem j.1
  have u2 : ∀ j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂), 0 ≤ (1 : Fin 2 ⊕ ρ₁ → ℝ) j.1 * astray j.2 ∧ (1 : Fin 2 ⊕ ρ₁ → ℝ) j.1 * astray j.2 ≤ 1 := fun j => by simpa using astray_mem j.2
  have g1 := weighs_astray c₁.inj X0
  have g2 := weighs_astray c₂.inj X0
  have g3 := weighs_all c₁.inj X0
  have g4 := weighs_all c₂.inj X0
  have β0 : 0 ≤ Real.sqrt 2 * Real.sqrt (1 + 2 * X ^ 2) + 2 * X := by positivity
  have e1 := Lasers.Moves.eventually_branches R1 M0 ht (Θ := fun j n κ => t n * (pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ) (fun j n => (mE j).const_mul _) fly.meas
    (fun j η κ => by simpa using fly.tendsto ht j η κ one_pos) T1 (fun j => Pi.single j (extend f j)) ha (start.congr fun n => by
      congr 2; funext i
      simp only [branchSum, one]
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]) hε
  have e2 := eventually_two_pulses M0 R1 R2 fly ht T0 T1 W0 T2 W0' (extend f) ha start hb flight hε
  filter_upwards [e1, e2] with n h1 h2
  refine ⟨fun s hs => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩⟩
  · rw [w1]
    exact (near u1 (h1 s hs)).trans (add_le_add_left (size_first_le g1 g4 (fun c i j => (T1 c).tame hs i j) (b1 s hs) hf (fun j => (mE j).const_mul _)) _)
  · rw [w2, mul_comm (Real.sqrt 2 * X)]
    exact (near u2 (h1 s hs)).trans (add_le_add_left (size_first_le g3 g2 (fun c i j => (T1 c).tame hs i j) (b1 s hs) hf (fun j => (mE j).const_mul _)) _)
  · rw [w1]
    exact (near u1 (h2 s hs)).trans (add_le_add_left (size_second_le g1 g4 (by positivity) β0 (fun c i j => (T1 c).tame hσ i j) (b1 σ hσ) (fun c i j => (T2 c).tame hs i j) (b2 s hs) hf
      (fun c => ((mE c.1).add (mE c.2)).const_mul _)) _)
  · rw [w2, mul_comm (4 * X)]
    exact (near u2 (h2 s hs)).trans (add_le_add_left (size_second_le g3 g2 β0 (by positivity) (fun c i j => (T1 c).tame hσ i j) (b1 σ hσ) (fun c i j => (T2 c).tame hs i j) (b2 s hs) hf
      (fun c => ((mE c.1).add (mE c.2)).const_mul _)) _)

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

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- The two states of each atom are some of all states. -/
lemma sizeOf₂_two_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet S) :
    sizeOf₂ (fun i => y (rung₂ i)) ≤ sizeOf₂ y := by
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type]
  have : ∀ x z, 0 ≤ ‖y (x, z)‖ ^ 2 := fun _ _ => sq_nonneg _
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun x _ => le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun z _ => this _ _)) (Finset.sum_nonneg fun x _ => add_nonneg
    (Finset.sum_nonneg fun z _ => this _ _) (Finset.sum_nonneg fun z _ => this _ _))

/-- The numbers of the two pulses together. -/
lemma cost_numbers {K X F θ g₁ g₂ x₀ x₁ : ℝ} (K0 : 0 ≤ K) (X0 : 0 ≤ X) (X1 : X ≤ 1) (F0 : 0 ≤ F) (θ0 : 0 ≤ θ) (h₁ : g₁ ≤ 2 * K) (h₂ : g₂ ≤ 2 * K)
    (s1 : x₀ ≤ g₁ * (Real.sqrt 2 * X * Real.sqrt (1 + 2 * X ^ 2) * (2 * F) + θ)) (s2 : x₁ ≤ x₀ + g₂ * (4 * X * (Real.sqrt 2 * Real.sqrt (1 + 2 * X ^ 2) + 2 * X) * (2 * F) + θ)) :
    x₁ ≤ 30 * (K * X) * (1 + 2 * X) * F + 4 * K * θ := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Real.sqrt (1 + 2 * X ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have r1 : r ≤ 1415 / 1000 := by rw [hr]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have v1 : v ≤ 1 + X ^ 2 := by rw [hv]; exact Real.sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (X ^ 2), add_sq 1 (X ^ 2)]⟩
  have v0 : 0 ≤ v := by rw [hv]; exact Real.sqrt_nonneg _
  have XX : X ^ 2 ≤ X := by rw [sq]; exact mul_le_of_le_one_left X0 X1
  rw [← hr, ← hv] at s1 s2
  have l1 := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r * X * v * (2 * F) + θ by positivity)
  have l2 := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 4 * X * (r * v + 2 * X) * (2 * F) + θ by positivity)
  have rv : r * v ≤ 1415 / 1000 * (1 + X) := mul_le_mul r1 (v1.trans (by linarith)) v0 (by norm_num)
  have num : 5 * (r * v) + 8 * X ≤ 15 / 2 * (1 + 2 * X) := by linarith
  have fin := mul_le_mul_of_nonneg_left num (show 0 ≤ 4 * (K * X) * F by positivity)
  linarith

/-- The numbers of the atoms astray. -/
lemma astray_numbers {X F θ : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 1) (F0 : 0 ≤ F) (θ0 : 0 ≤ θ) :
    Real.sqrt 2 * (4 * X * (Real.sqrt 2 * Real.sqrt (1 + 2 * X ^ 2) + 2 * X) * (2 * F) + θ) ≤ 20 * X * (1 + 2 * X) * F + 2 * θ := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Real.sqrt (1 + 2 * X ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have r1 : r ≤ 1415 / 1000 := by rw [hr]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have r2 : r * r = 2 := by rw [hr]; exact Real.mul_self_sqrt (by norm_num)
  have v1 : v ≤ 1 + X ^ 2 := by rw [hv]; exact Real.sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (X ^ 2), add_sq 1 (X ^ 2)]⟩
  have XX : X ^ 2 ≤ X := by rw [sq]; exact mul_le_of_le_one_left X0 X1
  rw [← hr, ← hv]
  have a1 := mul_le_mul_of_nonneg_right r1 X0
  have num : 2 * v + 2 * (r * X) ≤ 5 / 2 * (1 + 2 * X) := by linarith
  have fin := mul_le_mul_of_nonneg_left num (show 0 ≤ 8 * X * F by positivity)
  have a2 := mul_le_mul_of_nonneg_right r1 θ0
  have e : r * (4 * X * (r * v + 2 * X) * (2 * F) + θ) = 8 * X * F * (r * r * v + 2 * (r * X)) + r * θ := by ring
  rw [e, r2]
  linarith

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- The rungs next to the two states of each atom. -/
lemma sizeOf₂_sub_extend_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet S) {C : ℝ}
    (h₁ : sizeOf₂ (onlyAstray Prod.fst y) ≤ C) (h₂ : sizeOf₂ (onlyAstray Prod.snd y) ≤ C) : sizeOf₂ (y - extend fun i => y (rung₂ i)) ≤ Real.sqrt 2 * C := by
  have C0 := (sizeOf₂_nonneg _).trans h₁
  have sq : ∀ x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet S, sizeOf₂ x ^ 2 = ∑ j, ‖x j‖ ^ 2 := fun x => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have k1 := pow_le_pow_left₀ (sizeOf₂_nonneg _) h₁ 2
  have k2 := pow_le_pow_left₀ (sizeOf₂_nonneg _) h₂ 2
  rw [sq] at k1 k2 ⊢
  refine (Finset.sum_le_sum (g := fun j => ‖onlyAstray Prod.fst y j‖ ^ 2 + ‖onlyAstray Prod.snd y j‖ ^ 2) fun j _ => ?_).trans (by rw [Finset.sum_add_distrib]; linarith)
  obtain ⟨a | q, b | q'⟩ := j <;> simp [onlyAstray, extend, astray, rung₂]

/-- **What the other rungs cost a pair.** `b` are the amplitudes on the whole ladders after both pulses, and `b₂` those of an atom with only the two states. In the two states of each atom they differ by
at most the part `30 K X (1 + 2X)` of the amplitudes, in the mean square, long after the collision and for any number of rungs. On all rungs together they differ by at most the part `(30 K + 20) X (1 + 2X)`. -/
theorem eventually_ladder_close_all (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil) (X0 : 0 ≤ X) (X1 : X ≤ 1) {D : Set (Both Space3 Space3)}
    (hD : ∀ κ ∈ D, |A₁.detuning κ.fst| ≤ A₁.recoil ∧ |A₂.detuning κ.snd| ≤ A₂.recoil) {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
    (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
    (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ') (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {a b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : ∀ n, LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n))
    {a₂ b₂ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h' : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)) (same : ∀ n, a n 0 = extend (a₂ n 0))
    (start : Tendsto (fun n => ‖a₂ n 0 - fun i => mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i)‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, sizeOf₂ (fun i => b n ρ' (rung₂ i) - b₂ n ρ' i) ≤ 30 * (K * X) * (1 + 2 * X) * sizeOf₂ f + ε ∧
      sizeOf₂ (b n ρ' - extend (b₂ n ρ')) ≤ (30 * K + 20) * X * (1 + 2 * X) * sizeOf₂ f + ε := by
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
  obtain ⟨θ, hθ, hθε⟩ : ∃ θ > 0, (4 * K + 2) * θ ≤ ε := ⟨ε / (4 * K + 2), by positivity, by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith⟩
  filter_upwards [eventually_quiet_le c₁ c₂ R₁ R₂ X0 hD h₁ h₂ j₁ j₂ k₁ k₂ hf ht ha' hb' b0 start' hθ] with n hn
  have F0 := sizeOf₂_nonneg f
  have i₁ := rungs_injective c₁.inj c₁.ne
  have i₂ := rungs_injective c₂.inj c₂.ne
  have s1 := ladder_pulse_le (ladder_hermitian (energy := A₁.rungEnergy r₁) (rung := r₁) (P := A₁.mirror) (s₀ := 0) (g := A₁.mirrorProfile) (φ := A₁.χ))
    (ladder_hermitian (energy := A₂.rungEnergy r₂) (rung := r₂) (P := A₂.mirror) (s₀ := 0) (g := A₂.mirrorProfile) (φ := A₂.χ)) gm₁.nonneg gm₂.nonneg
    (sum_quiet_le i₁ gm₁ 0 _ _) (sum_quiet_le' i₁ gm₁ 0 _ _) (sum_quiet_le i₂ gm₂ 0 _ _) (sum_quiet_le' i₂ gm₂ 0 _ _) B0 P1 T0 (h n).mirror (ha' n) (by positivity)
    (fun s hs => (hn.1 s hs).1) (fun s hs => (hn.1 s hs).2)
  have s2 := ladder_pulse_le (ladder_hermitian (energy := A₁.rungEnergy r₁) (rung := r₁) (P := A₁.split) (s₀ := A₁.mirror.duration + A₁.delay) (g := A₁.splitProfile) (φ := φ₁ + A₁.freq * A₁.delay))
    (ladder_hermitian (energy := A₂.rungEnergy r₂) (rung := r₂) (P := A₂.split) (s₀ := A₂.mirror.duration + A₂.delay) (g := A₂.splitProfile) (φ := φ₂ + A₂.freq * A₂.delay)) gs₁.nonneg gs₂.nonneg
    (sum_quiet_le i₁ gs₁ _ _ _) (sum_quiet_le' i₁ gs₁ _ _ _) (sum_quiet_le i₂ gs₂ _ _ _) (sum_quiet_le' i₂ gs₂ _ _ _) B0 P2 R0 (h n).split (hb' n) (by positivity)
    (fun s hs => (hn.2 s hs).1) (fun s hs => (hn.2 s hs).2)
  have z1 : sizeOf₂ (a n 0 - a' n 0) = 0 := by rw [a0, same, sub_self]; simp [sizeOf₂]
  have z2 : sizeOf₂ (b n ρ₀ - b' n ρ₀) = sizeOf₂ (a n σ - a' n σ) := by
    refine Eq.trans ?_ (sizeOf₂_phase (θ := fun j κ => -(t n * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy j κ)) (fun j => ((P1.energy j).measurable.const_mul _).neg) _)
    congr 1; funext j
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, (h n).flight, b0]; rfl
  have few : sizeOf₂ (fun i => b n ρ' (rung₂ i) - b₂ n ρ' i) ≤ sizeOf₂ (b n ρ' - b' n ρ') := by
    simp only [← two n]; exact sizeOf₂_two_le (b n ρ' - b' n ρ')
  rw [z1, zero_add] at s1
  rw [z2] at s2
  have num := cost_numbers K0 X0 X1 F0 hθ.le (by linarith) (by linarith) s1 s2
  refine ⟨few.trans (num.trans (add_le_add_right (by linarith) _)), ?_⟩
  -- the atoms astray
  have aw := sizeOf₂_sub_extend_le (b' n ρ') (hn.2 ρ' ⟨R0, le_rfl⟩).1 (hn.2 ρ' ⟨R0, le_rfl⟩).2
  rw [show (fun i => b' n ρ' (rung₂ i)) = b₂ n ρ' from funext (two n)] at aw
  have e : b n ρ' - extend (b₂ n ρ') = (b n ρ' - b' n ρ') + (b' n ρ' - extend (b₂ n ρ')) := by abel
  rw [e]
  refine (sizeOf₂_add_le _ _).trans ((add_le_add num (aw.trans (astray_numbers X0 X1 F0 hθ.le))).trans ?_)
  linarith

/-- **What the other rungs cost a pair.** `b` are the amplitudes on the whole ladders after both pulses, and `b₂` those of an atom with only the two states. In the two states of each atom they differ by
at most the part `30 K X (1 + 2X)` of the amplitudes, in the mean square, long after the collision and for any number of rungs. -/
theorem eventually_ladder_close (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil) (X0 : 0 ≤ X) (X1 : X ≤ 1) {D : Set (Both Space3 Space3)}
    (hD : ∀ κ ∈ D, |A₁.detuning κ.fst| ≤ A₁.recoil ∧ |A₂.detuning κ.snd| ≤ A₂.recoil) {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
    (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
    (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ') (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {a b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : ∀ n, LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n))
    {a₂ b₂ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h' : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)) (same : ∀ n, a n 0 = extend (a₂ n 0))
    (start : Tendsto (fun n => ‖a₂ n 0 - fun i => mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i)‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, sizeOf₂ (fun i => b n ρ' (rung₂ i) - b₂ n ρ' i) ≤ 30 * (K * X) * (1 + 2 * X) * sizeOf₂ f + ε :=
  (eventually_ladder_close_all c₁ c₂ R₁ R₂ X0 X1 hD h₁ h₂ j₁ j₂ k₁ k₂ hf ht h h' same start hε).mono fun _ h => h.1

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
