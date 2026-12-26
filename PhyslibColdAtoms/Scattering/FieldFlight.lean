/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LightFlightTime

/-!
# Couplings that act on the flight between the pulses

## Overview

The files on light so far take an atom in the quantum field during the two pulses, and a free atom on the long flight between them. But the field is there at all times. This file lets couplings act on the way too, as long as they are the same at all places. Then they don't change the momentum of the atom in the frame of its state, and
the amplitudes follow one matrix for each momentum exactly.

## Key results

* `Lasers.Everywhere`, `Lasers.Everywhere.moves` : couplings that are the same everywhere, and their exact motion.
* `WayPulses` : a pair that flies through both pulses, with couplings on the way between them. `exists_wayPulses` : every start has such a flight.
* `way_le` : the way takes the two states of the ideal pulses where the free flight takes them, up to a common phase and a small error.
* `way_flight_le` : **after both pulses the pair is within `(2 (z₁ + z₂) + 4 (w₁ + w₂) + 4 (y₁ + y₂)) ‖f‖ + 2 nearCost` of the ideal one.**

## Hypotheses

Those of `NearFlightTime` for the pulses. On the way the couplings of each atom are the same everywhere, and they change its two states by at most `y₁` or `y₂` (`IdleWay`). There is no force between the two atoms.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Couplings that are the same everywhere -/

section Same

variable {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]

/-- **Couplings that are the same at all places.** They don't change the momentum of the atom. -/
def Lasers.Everywhere (L : Lasers ι S) : Prop := ∀ i j, ∃ c : ℂ, ∀ v, L.profile i j v = c

/-- A constant function of the place is a number. -/
lemma atPlace_const (c : ℂ) (T : ℝ) (f : Packet S) : atPlace (fun _ : S => c) T f = c • f := by
  rw [atPlace_apply, mult_const, map_smul, LinearIsometryEquiv.symm_apply_apply]

variable [Fintype ι] [DecidableEq ι] {L : Lasers ι S} {A B : ℝ} {u : S → S} {T s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}

/-- **Then the amplitudes follow one matrix for each momentum exactly**, without any error of the place. -/
theorem Lasers.Everywhere.moves (same : L.Everywhere) (hL : L.Regular A B) (hA : 0 ≤ A) (cu : Measurable u) (h : L.Turns u s₀ s₁ W) (F : ι → Packet S) : L.Moves T s₀ s₁ fun s => turned (W s) F := by
  refine ⟨h.continuousOn_turned F, fun s hs => hasDerivWithinAt_pi.2 fun i => (h.hasDerivWithinAt_turned hL hA cu F hs i).congr_deriv ?_⟩
  rw [Lasers.push]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  obtain ⟨c, hc⟩ := same i k
  have t1 : Tame fun κ => ph (s * L.energy i κ) := tame_ph (θ := fun κ => s * L.energy i κ) ((hL.energy i).measurable.const_mul s)
  have t2 : Tame fun κ => ph (-(s * L.energy k κ)) := tame_ph (θ := fun κ => -(s * L.energy k κ)) ((hL.energy k).measurable.const_mul s).neg
  rw [show L.profile i k = fun _ => c from funext hc, atPlace_const, map_smul, mult_mult t1 t2, ← mult_const_mul (t1.mul t2)]
  congr 2
  funext κ
  rw [show s * (L.energy i κ - L.energy k κ) = s * L.energy i κ + -(s * L.energy k κ) by ring, ph_add]

/-- Every motion is of this kind. -/
theorem Lasers.Everywhere.eq_turned (same : L.Everywhere) (hL : L.Regular A B) (hA : 0 ≤ A) (cu : Measurable u) (h : L.Turns u s₀ s₁ W) (W0 : ∀ κ, W s₀ κ = 1) (hs : s₀ ≤ s₁) {c : ℝ → ι → Packet S} (hc : L.Moves T s₀ s₁ c) : c s₁ = turned (W s₁) (c s₀) :=
  Lasers.Moves.unique hL hA hc (same.moves hL hA cu h (c s₀)) (by rw [show W s₀ = fun _ => 1 from funext W0]; exact (turned_one _).symm) s₁ (right_mem_Icc.2 hs)

end Same

/-! ## B. A pair on the way -/

section Way

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **A pair flies through a mirror pulse and a splitting pulse, with couplings also on the way between them**: during the mirror pulses (`a`), on the way (`c`), from the end of the mirror pulses at `σ` to the start `t + ρ₀` of the splitting pulses, and during these (`b`). `F₁` and `F₂` are the couplings on the way.
The time is counted from the start of the mirror pulses. -/
structure WayPulses (M₁ F₁ N₁ : Lasers ι₁ S₁) (M₂ F₂ N₂ : Lasers ι₂ S₂) (t t' σ ρ₀ ρ₁ : ℝ) (a c b : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)) : Prop where
  mirror : (pairLasers M₁ M₂).Moves t 0 σ a
  way : (pairLasers F₁ F₂).Moves t σ (t + ρ₀) c
  meet : c σ = a σ
  split : (pairLasers N₁ N₂).Moves t' ρ₀ ρ₁ b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c (t + ρ₀) n)

/-- **Every start has such a flight.** -/
theorem exists_wayPulses {M₁ F₁ N₁ : Lasers ι₁ S₁} {M₂ F₂ N₂ : Lasers ι₂ S₂} {A B A' B' A'' B'' : ℝ} (m : (pairLasers M₁ M₂).Sound A B) (f : (pairLasers F₁ F₂).Sound A' B') (n : (pairLasers N₁ N₂).Sound A'' B'') {t t' σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (ht : σ ≤ t + ρ₀)
    (x : ι₁ × ι₂ → Packet (Both S₁ S₂)) : ∃ a c b, WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t t' σ ρ₀ ρ' a c b ∧ a 0 = x := by
  obtain ⟨a, ha, a0⟩ := Lasers.solvable m.regular m.switched t hσ x
  obtain ⟨c, hc, c0⟩ := Lasers.solvable f.regular f.switched t ht (a σ)
  obtain ⟨b, hb, b0⟩ := Lasers.solvable n.regular n.switched t' hρ fun n => mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c (t + ρ₀) n)
  exact ⟨a, c, b, ⟨ha, hc, c0, hb, fun n => congrFun b0 n⟩, a0⟩

omit [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] [Fintype ι₁] [Fintype ι₂] [InnerProductSpace ℝ S₁] [InnerProductSpace ℝ S₂] [NormedAddCommGroup S₁] [NormedAddCommGroup S₂] in
lemma pairLasers_everywhere {L₁ : Lasers ι₁ S₁} {L₂ : Lasers ι₂ S₂} (h₁ : L₁.Everywhere) (h₂ : L₂.Everywhere) : (pairLasers L₁ L₂).Everywhere := fun i j => by
  obtain ⟨c, hc⟩ := h₁ i.1 j.1
  obtain ⟨c', hc'⟩ := h₂ i.2 j.2
  refine ⟨if i.2 = j.2 then c else c', fun v => ?_⟩
  simp only [pairLasers, hc, hc']

end Way

section Close

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

lemma turned_add {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] (W : S → Matrix ι ι ℂ) (x y : ι → Packet S) : turned W (x + y) = turned W x + turned W y := by
  funext i; simp only [turned, Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma turned_smul {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] (W : S → Matrix ι ι ℂ) (c : ℂ) (x : ι → Packet S) : turned W (c • x) = c • turned W x := by
  funext i; simp only [turned, Pi.smul_apply, map_smul, Finset.smul_sum]

lemma turned_sum {S ι β : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] [Fintype β] (W : S → Matrix ι ι ℂ) (x : β → ι → Packet S) : turned W (∑ b, x b) = ∑ b, turned W (x b) := by
  funext i
  simp only [turned, Finset.sum_apply, map_sum]
  exact Finset.sum_comm

/-- Parts that have no phases of their own. -/
lemma branchSum_zero {S ι β : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype β] (G : β → ι → Packet S) : branchSum (fun _ _ => 0) G = ∑ b, G b := by
  funext i
  rw [branchSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [neg_zero, ph_zero]
  exact (mult_const 1 _).trans (one_smul _ _)

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- A map that keeps the number of atoms, on a state that is near one that it hardly changes. -/
lemma sizeOf₂_split_le {ι : Type*} [Fintype ι] {V : (ι → Packet (Both Space3 Space3)) → ι → Packet (Both Space3 Space3)} (add : ∀ x y, V (x + y) = V x + V y) (smul : ∀ (c : ℂ) x, V (c • x) = c • V x) (size : ∀ x, sizeOf₂ (V x) ≤ sizeOf₂ x) (c x y : ι → Packet (Both Space3 Space3)) {γ₀ γ : ℂ}
    (g₀ : ‖γ₀‖ = 1) (g : ‖γ‖ = 1) : sizeOf₂ (V c - (γ₀ * γ) • (x + y)) ≤ sizeOf₂ (c - γ₀ • (x + y)) + (2 * sizeOf₂ x + sizeOf₂ (V y - γ • y)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = c - γ₀ • (x + y) := ⟨_, rfl⟩
  have e : V c = V d + γ₀ • (V x + V y) := by rw [← add x y, ← smul, ← add, hd, sub_add_cancel]
  have split : V c - (γ₀ * γ) • (x + y) = V d + (γ₀ • V x + ((-(γ₀ * γ)) • x + γ₀ • (V y - γ • y))) := by
    rw [e]
    simp only [smul_add, smul_sub, neg_smul, mul_smul]
    abel
  rw [← hd]
  rw [split]
  refine (sizeOf₂_add_le _ _).trans ((add_le_add (size _) ((sizeOf₂_add_le _ _).trans (add_le_add le_rfl (sizeOf₂_add_le _ _)))).trans ?_)
  rw [sizeOf₂_smul, sizeOf₂_smul, sizeOf₂_smul, norm_neg, norm_mul, g₀, g]
  linarith [size x]

/-- The state `y₀` alone, with the matrices of the way for each of its parts. -/
lemma way_part_le {W : Fin 2 × Fin 2 → Both Space3 Space3 → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ} (tW : ∀ a i j, Tame fun κ => W a κ i j) (same : ∀ a x, turned (W a) x = turned (W 0) x) {D : Set (Both Space3 Space3)} {γ : ℂ} {z : ℝ} (z0 : 0 ≤ z)
    (near : ∀ a, ∀ κ ∈ D, ‖(WithLp.toLp 2 fun j => W a κ j (rung₂ a) - γ * liftRung (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) a j : EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)))‖ ≤ z) {y₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hy : ∀ a, ∀ᵐ κ, κ ∉ D → y₀ a κ = 0) :
    sizeOf₂ (turned (W 0) (extend y₀) - γ • extend y₀) ≤ z * ∑ a, ‖y₀ a‖ := by
  have gap := branch_gap_le (θ := fun _ _ => 0) (fun _ => measurable_const) (M := W) (M₀ := fun _ _ => 1) tW (fun _ _ _ => tame_const _) (i := id) (G := y₀) hy z0 near
  have parts : (∑ a, Pi.single a (y₀ a) : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) = y₀ := Finset.univ_sum_single y₀
  have parts' : (∑ a, Pi.single (rung₂ a) (y₀ a) : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) = extend y₀ := by
    have k := extend_parts (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun _ : Fin 2 × Fin 2 => fun _ => 0) id y₀
    rw [branchSum_zero, branchSum_zero] at k
    simp only [id] at k
    rw [← k, parts]
  simp only [branchSum_zero, turned_one, id, same] at gap
  rwa [parts, ← turned_sum, parts'] at gap

/-- **The two states of an ideal pulse on the way**, with couplings that hardly change them: `z` bounds by how much, up to a common phase `γ`. `y₀` is close to the state `x₀` of the pair and has its momenta in the window. -/
theorem way_le {F₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {F₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} {A B : ℝ} (S : (pairLasers F₁ F₂).Sound A B) (e₁ : F₁.Everywhere) (e₂ : F₂.Everywhere) (H₂ : F₂.Hermitian) (d₁ : ∀ i s, F₁.strength i i s = 0) (d₂ : ∀ i s, F₂.strength i i s = 0)
    {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {D₁ D₂ : Set Space3} {γ₁ γ₂ : ℂ} (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1) {z₁ z₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (n₁ : ∀ a, NearIdeal F₁ (fun _ _ => 1) (fun _ => 0) s₀ s₁ D₁ a γ₁ z₁) (n₂ : ∀ a, NearIdeal F₂ (fun _ _ => 1) (fun _ => 0) s₀ s₁ D₂ a γ₂ z₂)
    {c : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hc : (pairLasers F₁ F₂).Moves T s₀ s₁ c) (x₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) {y₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hy : ∀ a, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → y₀ a κ = 0) {γ₀ : ℂ} (g₀ : ‖γ₀‖ = 1) :
    sizeOf₂ (c s₁ - (γ₀ * (γ₁ * γ₂)) • extend x₀) ≤ sizeOf₂ (c s₀ - γ₀ • extend x₀) + 2 * sizeOf₂ (x₀ - y₀) + (z₁ + z₂) * ∑ a, ‖y₀ a‖ := by
  have E := pairLasers_everywhere e₁ e₂
  have dk : (dark (fun _ : Fin 2 => fun _ : Space3 => (0 : ℝ))).Turns (fun _ => 0) s₀ s₁ fun _ _ => 1 :=
    ⟨fun _ _ _ => measurable_const, ⟨1, fun _ _ _ i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩, fun _ _ _ => continuousOn_const, fun s _ κ i j => by simpa [dark] using hasDerivWithinAt_const s _ _⟩
  choose W tW W0 cW using fun a : Fin 2 × Fin 2 => (n₁ a.1).pair hs (n₂ a.2) H₂ d₁ d₂ dk (fun _ => rfl) (fun _ _ _ _ => by simp [dark]) g₁
  -- all of these matrices do the same
  have go := fun (a : Fin 2 × Fin 2) {y : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : (pairLasers F₁ F₂).Moves T s₀ s₁ y) => E.eq_turned S.regular S.nonneg measurable_const (tW a) (W0 a) hs h
  have same : ∀ a x, turned (W a s₁) x = turned (W 0 s₁) x := fun a x => by
    obtain ⟨y, hy, y0⟩ := Lasers.solvable S.regular S.switched T hs x
    rw [← y0, ← go a hy, ← go 0 hy]
  have size : ∀ x, sizeOf₂ (turned (W 0 s₁) x) ≤ sizeOf₂ x := fun x => by
    obtain ⟨y, hy, y0⟩ := Lasers.solvable S.regular S.switched T hs x
    have k := hy.sizeOf₂_le S.regular S.hermitian (right_mem_Icc.2 hs)
    rwa [go 0 hy, y0] at k
  have hs1 : s₁ ∈ Icc s₀ s₁ := right_mem_Icc.2 hs
  have gap := way_part_le (W := fun a => W a s₁) (fun a i j => (tW a).tame hs1 i j) same (D := {κ | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂}) z0 (γ := γ₁ * γ₂) (fun a κ hκ => by
    have k := cW a κ hκ.1 hκ.2
    have e : (Matrix.of fun i j : Fin 2 × Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j.2) = 1 := by
      ext i j; simp only [Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]; split_ifs <;> simp_all
    rwa [e] at k) hy
  have ex : extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) x₀ = extend (x₀ - y₀) + extend y₀ := by rw [extend_sub]; abel
  have k := sizeOf₂_split_le (V := turned (W 0 s₁)) (turned_add _) (turned_smul _) size (c s₀) (extend (x₀ - y₀)) (extend y₀) g₀ (γ := γ₁ * γ₂) (by rw [norm_mul, g₁, g₂, one_mul])
  rw [← ex, sizeOf₂_extend, ← go 0 hc] at k
  linarith

end Close

/-! ## C. Both pulses and the way between them -/

section Parts

variable {S ι β : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype β] [DecidableEq ι]

/-- Parts in a window add up to a state in the window. -/
lemma branchSum_off {θ : β → S → ℝ} (mθ : ∀ b, Measurable (θ b)) (i : β → ι) {g : β → Packet S} {D : Set S} (hg : ∀ b, ∀ᵐ κ, κ ∉ D → g b κ = 0) (j : ι) : ∀ᵐ κ, κ ∉ D → branchSum θ (fun b => Pi.single (i b) (g b)) j κ = 0 := by
  have h1 : ∀ᵐ κ, ∀ b, κ ∉ D → (Pi.single (M := fun _ => Packet S) (i b) (g b) j) κ = 0 := ae_all_iff.2 fun b => by
    by_cases h : j = i b
    · subst h; simpa using hg b
    · rw [Pi.single_eq_of_ne h]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure S)] with κ hκ _
      rw [hκ]; rfl
  have h2 := ae_all_iff.2 fun b => coeFn_mult (tame_ph_neg (mθ b)) (Pi.single (M := fun _ => Packet S) (i b) (g b) j)
  filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (f := fun b => mult (fun κ => ph (-θ b κ)) (Pi.single (M := fun _ => Packet S) (i b) (g b) j)), h1, h2] with κ k0 k1 k2 hκ
  rw [branchSum, k0, Finset.sum_apply]
  exact Finset.sum_eq_zero fun b _ => by rw [k2 b, k1 b hκ, mul_zero]

/-- The parts have at least the size of their sum. -/
lemma sum_branchSum_le [Fintype ι] {θ : β → S → ℝ} (mθ : ∀ b, Measurable (θ b)) (i : β → ι) (g : β → Packet S) : ∑ j, ‖branchSum θ (fun b => Pi.single (i b) (g b)) j‖ ≤ ∑ b, ‖g b‖ := by
  have one : ∀ j, ‖branchSum θ (fun b => Pi.single (i b) (g b)) j‖ ≤ ∑ b, ‖(Pi.single (M := fun _ => Packet S) (i b) (g b) j)‖ := fun j => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
    rw [norm_mult_ph (θ := fun κ => -θ b κ) (mθ b).neg])
  refine (Finset.sum_le_sum fun j _ => one j).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => ?_).le
  rw [Finset.sum_eq_single (i b) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, norm_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]

end Parts

section Whole

variable {A₁ A₂ : FlyingAtom} {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {B₁ B₂ : ℝ} {k₁ : AtomLasers A₁ ρ₁ Unit B₁} {k₂ : AtomLasers A₂ ρ₂ Unit B₂} {K : FlightNumbers}

/-- **What acts on an atom on the way between the pulses.** It is the same at all places. -/
structure WayLasers (F : Lasers (Fin 2 ⊕ ρ₁) Space3) : Prop where
  one : ∃ M B, F.OneAtom M B
  same : F.Everywhere

/-- **On the way the two states of the ideal pulses change by at most `z`**, for the momenta in `D₁` and up to a common phase. The way takes the time from `s₀` to `s₁`. -/
def IdleWay (F : Lasers (Fin 2 ⊕ ρ₁) Space3) (D₁ : Set Space3) (s₀ s₁ z : ℝ) : Prop := ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ a, NearIdeal F (fun _ _ => 1) (fun _ => 0) s₀ s₁ D₁ a γ z

/-- Two states with a free flight between them, and a third one near the later state, taken back to the earlier time. -/
lemma before_flight {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] {θ : ι → S → ℝ} (mθ : ∀ i, Measurable (θ i)) {x y X : ι → Packet S} (h : ∀ i, y i = mult (fun κ => ph (-θ i κ)) (x i)) {D : Set S} (hX : ∀ i, ∀ᵐ κ, κ ∉ D → X i κ = 0) :
    ∃ x' : ι → Packet S, sizeOf₂ (x - x') = sizeOf₂ (y - X) ∧ (∀ i, ‖x' i‖ = ‖X i‖) ∧ ∀ i, ∀ᵐ κ, κ ∉ D → x' i κ = 0 := by
  have p1 : ∀ i, Tame fun κ => ph (θ i κ) := fun i => tame_ph (mθ i)
  have p2 : ∀ i, Tame fun κ => ph (-θ i κ) := fun i => tame_ph_neg (mθ i)
  refine ⟨fun i => mult (fun κ => ph (θ i κ)) (X i), ?_, fun i => norm_mult_ph (mθ i) _, fun i => ?_⟩
  · have back : (x - fun i => mult (fun κ => ph (θ i κ)) (X i)) = fun i => mult (fun κ => ph (θ i κ)) ((y - X) i) := by
      funext i
      have e : (fun κ => ph (θ i κ) * ph (-θ i κ)) = fun _ => 1 := funext fun κ => by rw [← ph_add, add_neg_cancel, ph_zero]
      rw [Pi.sub_apply, Pi.sub_apply, map_sub, h, mult_mult (p1 i) (p2 i), e, mult_const, one_smul]
    rw [back]; exact sizeOf₂_phase mθ (y - X)
  · filter_upwards [hX i, coeFn_mult (p1 i) (X i)] with κ k1 k2 hκ
    rw [k2, k1 hκ, mul_zero]

/-- The free phase of the flight does the same to both motions. -/
lemma after_way {M₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {M₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} (cE : ∀ n, Measurable ((pairLasers M₁ M₂).energy n)) (u₁ : ∀ a, M₁.energy (.inl a) = A₁.energy a) (u₂ : ∀ a, M₂.energy (.inl a) = A₂.energy a) {t σ ρ₀ ρ' φ₁ φ₂ : ℝ}
    {a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂') {c b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hb : ∀ n, b n = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c n)) (γ : ℂ) :
    sizeOf₂ (b - γ • extend (b₂' ρ₀)) = sizeOf₂ (c - γ • extend (a₂ σ)) := by
  have e0 : b - γ • extend (b₂' ρ₀) = fun j => mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy j κ))) ((c - γ • extend (a₂ σ) : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) j) := by
    funext j
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hb, extend_flight u₁ u₂ h, map_sub, map_smul]
  rw [e0]
  exact sizeOf₂_phase (θ := fun j κ => -(t * (pairLasers M₁ M₂).energy j κ)) (fun j => ((cE j).const_mul t).neg) _

/-- **From the end of the mirror pulses to the start of the splitting pulses.** `X` is the sum of the parts of the pair after ideal mirror pulses. -/
lemma way_between_le {M₁ N₁ F₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {M₂ N₂ F₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} (cE : ∀ n, Measurable ((pairLasers M₁ M₂).energy n)) (mE : ∀ i, Measurable ((pairMirror A₁ A₂).energy i)) (u₁ : ∀ a, M₁.energy (.inl a) = A₁.energy a) (u₂ : ∀ a, M₂.energy (.inl a) = A₂.energy a) (e₁ : WayLasers F₁) (e₂ : WayLasers F₂)
    {t σ ρ₀ ρ' y₁ y₂ φ₁ φ₂ : ℝ} (hs : σ ≤ t + ρ₀) {D₁ D₂ : Set Space3} (y0 : 0 ≤ y₁ + y₂) {γ₁ γ₂ : ℂ} (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1) (r₁ : ∀ a, NearIdeal F₁ (fun _ _ => 1) (fun _ => 0) σ (t + ρ₀) D₁ a γ₁ y₁) (r₂ : ∀ a, NearIdeal F₂ (fun _ _ => 1) (fun _ => 0) σ (t + ρ₀) D₂ a γ₂ y₂)
    {a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂') {a c b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hab : WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t (2 * t) σ ρ₀ ρ' a c b)
    {X : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hX : ∀ i, ∀ᵐ κ : Both Space3 Space3, κ ∉ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂} → X i κ = 0) {γ₀ : ℂ} (g₀ : ‖γ₀‖ = 1) :
    sizeOf₂ (b ρ₀ - (γ₀ * (γ₁ * γ₂)) • extend (b₂' ρ₀)) ≤ sizeOf₂ (a σ - γ₀ • extend (a₂ σ)) + 2 * sizeOf₂ (b₂' ρ₀ - X) + (y₁ + y₂) * ∑ i, ‖X i‖ := by
  obtain ⟨M, B, O₁⟩ := e₁.one
  obtain ⟨M', B', O₂⟩ := e₂.one
  obtain ⟨x', n0, n1, n2⟩ := before_flight (θ := fun i κ => t * (pairMirror A₁ A₂).energy i κ) (fun i => (mE i).const_mul t) h.flight hX
  have k := way_le (sound_pair O₁ O₂) e₁.same e₂.same O₂.hermitian O₁.diag O₂.diag hs g₁ g₂ y0 r₁ r₂ hab.way (a₂ σ) n2 g₀
  rw [n0, Finset.sum_congr rfl fun i _ => n1 i, hab.meet] at k
  exact (after_way cE u₁ u₂ h hab.flight _).trans_le k

/-- The sum of all errors. -/
lemma way_total {A : FlyingAtom} (b₁ : K.Bound A) (o : K.Ordered) (N0 : 0 ≤ K.N) (V0 : 0 ≤ K.V) {t lam d z w y T x J : ℝ} (J0 : 0 ≤ J) (ht : 0 < t) (l0 : 0 ≤ lam) (d0 : 0 ≤ d) (sA : 0 ≤ K.mirrorAll) (sB : 0 ≤ K.splitAll) (z0 : 0 ≤ z) (hx : x ≤ 2 * T) :
    z * x + (2 * d + K.σ * ((J + 2) * (8 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.mirrorAll t lam))) + 2 * (d + K.σ * (16 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.mirrorAll t lam)) + y * (4 * T) +
      (4 * w * T + (2 * (d + K.σ * (16 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.mirrorAll t lam)) + (K.ρ₁ - K.ρ₀) * ((J + 2) *
        (32 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.splitAll (2 * t) (lam + K.mirrorAll * K.N / (2 * t)))))) ≤
      (2 * z + 4 * w + 4 * y) * T + 2 * (4 * d + 8 * K.a * (J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll t lam) := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have q0 : 0 ≤ K.q := (norm_nonneg _).trans b₁.kick_le
  have τ0 : 0 ≤ K.τ := σ0.trans o.σ_le
  have R0 : 0 ≤ K.ρ₁ - K.ρ₀ := sub_nonneg.2 o.ρ_le
  obtain ⟨P, hP⟩ : ∃ P, P = placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll t lam := ⟨_, rfl⟩
  have V0' : 0 ≤ K.V + 4 * K.r * K.q * K.N := by positivity
  have add : K.mirrorAll + K.splitAll = K.slopeAll := by unfold FlightNumbers.mirrorAll FlightNumbers.splitAll FlightNumbers.slopeAll; ring
  have r1 : placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.mirrorAll t lam ≤ P := by
    rw [hP]; exact placeRate_mono (ℓ := 0) m0 n0 r0 N0 V0' τ0 sA ht le_rfl (by simp) (by linarith)
  have r2 : placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.splitAll (2 * t) (lam + K.mirrorAll * K.N / (2 * t)) ≤ P := by
    rw [hP]; exact placeRate_mono (ℓ := K.mirrorAll) m0 n0 r0 N0 V0' τ0 sB ht (by linarith) (by gcongr; linarith) add.le
  rw [← hP]
  have P0 : 0 ≤ P := by rw [hP, placeRate]; have : 0 ≤ K.slopeAll := by linarith
                        positivity
  have y1 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ K.σ * (J + 10) * (8 * K.a) by positivity)
  have y2 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ (K.ρ₁ - K.ρ₀) * (J + 2) * (32 * K.a) by positivity)
  have y3 := mul_le_mul_of_nonneg_left hx z0
  have x1 : 0 ≤ K.σ * K.a * P * (J + 2) := by positivity
  have x2 : 0 ≤ (K.ρ₁ - K.ρ₀) * K.a * P * (J + 10) := by positivity
  linarith

/-- **Both pulses and the way between them, after a flight of the time `t`.** Compared with `near_flight_le` the way costs `4 (y₁ + y₂) ‖f‖`, and what is lost because the flight is finite counts twice. -/
theorem way_flight_le (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {z₁ z₂ w₁ w₂ y₁ y₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂) (y0 : 0 ≤ y₁ + y₂)
    (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂) {F₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {F₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} (e₁ : WayLasers F₁) (e₂ : WayLasers F₂) {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t)
    (r₁ : IdleWay F₁ D₁ K.σ (t + K.ρ₀) y₁) (r₂ : IdleWay F₂ D₂ K.σ (t + K.ρ₀) y₂) {D : Set (Both Space3 Space3)} {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : K.Wave A₁ A₂ D t lam e f)
    (off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0) {a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂')
    (start : sizeOf₂ (a₂ 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d)
    {a c b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hab : WayPulses (k₁.mirror ()) F₁ (k₁.split () φ₁) (k₂.mirror ()) F₂ (k₂.split () φ₂) t (2 * t) K.σ K.ρ₀ K.ρ₁ a c b) (h0 : a 0 = extend (a₂ 0)) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ sizeOf₂ (b K.ρ₁ - γ • extend (b₂' K.ρ₁)) ≤
      (2 * (z₁ + z₂) + 4 * (w₁ + w₂) + 4 * (y₁ + y₂)) * sizeOf₂ f + 2 * K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t lam d := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have q0 : 0 ≤ K.q := (norm_nonneg _).trans b₁.kick_le
  have τ0 : 0 ≤ K.τ := σ0.trans o.σ_le
  have N0 : 0 ≤ K.N := (norm_nonneg _).trans (hf.size 0)
  have V0 : 0 ≤ K.V := (hf.spread 0 0).nonneg
  have l0 : 0 ≤ lam := (hf.steady 0).nonneg
  have R0 : 0 ≤ K.ρ₁ - K.ρ₀ := sub_nonneg.2 o.ρ_le
  obtain ⟨γ₁, η₁, g₁, e₁', t₁, m₁, s₁⟩ := i₁
  obtain ⟨γ₂, η₂, g₂, e₂', t₂, m₂, s₂⟩ := i₂
  obtain ⟨θ₁, q₁, r₁⟩ := r₁
  obtain ⟨θ₂, q₂, r₂⟩ := r₂
  obtain ⟨M₁, p₁, p₁'⟩ := k₁.one () φ₁
  obtain ⟨M₂, p₂, p₂'⟩ := k₂.one () φ₂
  have S1 := sound_pair p₁ p₂
  have S2 := sound_pair p₁' p₂'
  obtain ⟨b', mb', b0'⟩ := Lasers.solvable S2.regular S2.switched (2 * t) o.ρ_le (extend (b₂' K.ρ₀))
  obtain ⟨sm, first, near₁⟩ := near_first_le b₁ b₂ o h₁ h₂ z0 g₁ g₂ m₁ m₂ ht hτ hf off h start hab.mirror h0
  obtain ⟨sB, near₂⟩ := near_second_le b₁ b₂ o h₁ h₂ w0 e₁' e₂' (s₁ φ₁) (s₂ φ₂) ht hτ hf off sm h.split first mb' b0'
  have mE : ∀ i, Measurable ((pairMirror A₁ A₂).energy i) := fun i => by
    have := (S1.regular.energy (rung₂ i)).measurable
    have en : (pairLasers (k₁.mirror ()) (k₂.mirror ())).energy (rung₂ i) = (pairMirror A₁ A₂).energy i := by
      funext κ; simp only [pairLasers, pairMirror, rung₂, k₁.mirror_energy, k₂.mirror_energy, k₁.energy_two, k₂.energy_two]; rfl
    rwa [en] at this
  have H1 : (pairMirror A₁ A₂).Hermitian := pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)
  have e1 : K.σ ∈ Icc 0 K.σ := right_mem_Icc.2 σ0
  obtain ⟨g, hg⟩ : ∃ g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Packet (Both Space3 Space3), g = fun c => mult (fun κ => pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (f c.1) := ⟨_, rfl⟩
  have x2 : ∑ c, ‖g c‖ ≤ 4 * sizeOf₂ f := by rw [hg]; exact sum_parts_le H1 σ0 (fun a => pairMirror_turns (A₁ := A₁) (A₂ := A₂) a 0 K.σ) pairMirrorTurn_start f
  have mθ : ∀ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), Measurable fun κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ) := fun c => ((mE c.1).add (mE c.2)).const_mul _
  have gD : ∀ c, ∀ᵐ κ : Both Space3 Space3, κ ∉ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂} → g c κ = 0 := fun c => by
    rw [hg]
    filter_upwards [off c.1, coeFn_mult ((pairMirror_turns (A₁ := A₁) (A₂ := A₂) c.1 0 K.σ).tame e1 c.2 c.1) (f c.1)] with κ k1 k2 hκ
    rw [k2, k1 hκ, mul_zero]
  have way := way_between_le (fun n => (S1.regular.energy n).measurable) mE (fun a => by rw [k₁.mirror_energy]; exact k₁.energy_two a) (fun a => by rw [k₂.mirror_energy]; exact k₂.energy_two a) e₁ e₂ (by linarith [o.σ_le, o.ρ₀_nonneg]) y0 q₁ q₂ r₁ r₂ h hab
    (branchSum_off mθ (fun c => c.2) gD) (γ₀ := γ₁ * γ₂) (by rw [norm_mul, g₁, g₂, one_mul])
  have x3 := mul_le_mul_of_nonneg_left ((sum_branchSum_le mθ (fun c => c.2) g).trans x2) y0
  have first' : sizeOf₂ (b₂' K.ρ₀ - branchSum (fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) fun c => Pi.single c.2 (g c)) ≤
      d + K.σ * (16 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.mirrorAll t lam) := by rw [hg]; exact first
  have fin := second_pulse_le S2 o.ρ_le hab.split mb' (γ := γ₁ * γ₂ * (θ₁ * θ₂)) (η := η₁ * η₂) (by rw [norm_mul, norm_mul, norm_mul, g₁, g₂, q₁, q₂]; norm_num) (extend (b₂' K.ρ₁))
  rw [b0'] at fin
  refine ⟨γ₁ * γ₂ * (θ₁ * θ₂) * (η₁ * η₂), by simp only [norm_mul, g₁, g₂, q₁, q₂, e₁', e₂']; norm_num, ?_⟩
  have x1 : ∑ b, ‖f b‖ ≤ 2 * sizeOf₂ f := sum_norm_le_card f (by norm_num) (by simp; norm_num)
  have tot := way_total (w := w₁ + w₂) (y := y₁ + y₂) b₁ o N0 V0 (Real.sqrt_nonneg ((Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ℕ) : ℝ)) ht l0 ((sizeOf₂_nonneg _).trans start) (sm 0).nonneg sB z0 x1
  rw [FlightNumbers.nearCost]
  linarith

end Whole

end PhyslibColdAtoms.Scattering
