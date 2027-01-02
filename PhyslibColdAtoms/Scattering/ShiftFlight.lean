/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FieldShift

/-!
# A pair of atoms whose energies are shifted on the way

## Overview

The two atoms of a pair fly through the quantum field, and each only gets a phase, as in `FieldShift`. This file follows the wave of the pair.

## Key results

* `withPhases` : a wave with the phases of the shifts. `pairShift` : the shifts of a pair are the sums of those of its atoms.
* `ShiftedWay.pair` : two atoms that only get phases on the way.
* `way_shift_le` : **the state of a pair after the way**, for a start near the two ideal momenta.

## Hypotheses

Those of `FieldShift` for each atom. Each atom has its own modes, and there is no force between the atoms on the way.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. The phases that a shift gives -/

section Phases

variable {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]

/-- **The phases that the shifts `P` give in the time `T`.** -/
noncomputable def withPhases (T : ℝ) (P : ι → S → ℝ) (x : ι → Packet S) (i : ι) : Packet S := mult (fun κ => ph (-(T * P i κ))) (x i)

variable {T : ℝ} {P : ι → S → ℝ}

lemma withPhases_sub (x y : ι → Packet S) : withPhases T P (x - y) = withPhases T P x - withPhases T P y := by
  funext i; simp only [withPhases, Pi.sub_apply, map_sub]

lemma norm_withPhases (mP : ∀ i, Measurable (P i)) (x : ι → Packet S) (i : ι) : ‖withPhases T P x i‖ = ‖x i‖ := norm_mult_ph (θ := fun κ => -(T * P i κ)) ((mP i).const_mul T).neg _

lemma sizeOf₂_withPhases [Fintype ι] (mP : ∀ i, Measurable (P i)) (x : ι → Packet S) : sizeOf₂ (withPhases T P x) = sizeOf₂ x := by
  rw [sizeOf₂, sizeOf₂]; simp only [norm_withPhases mP]

/-- Two phases in turn. -/
lemma mult_ph_comm {θ : S → ℝ} (mθ : Measurable θ) {m : S → ℂ} (hm : Tame m) (f : Packet S) : mult (fun κ => ph (-θ κ)) (mult m f) = mult m (mult (fun κ => ph (-θ κ)) f) := by
  rw [mult_mult (tame_ph_neg mθ) hm, mult_mult hm (tame_ph_neg mθ)]
  congr 2; funext κ; exact mul_comm _ _

lemma turned_diagonal [Fintype ι] [DecidableEq ι] (x : ι → Packet S) : turned (fun κ => Matrix.diagonal fun i => ph (-(T * P i κ))) x = withPhases T P x := by
  funext i
  rw [turned, Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · simp only [Matrix.diagonal_apply_eq]; rfl
  · simp only [Matrix.diagonal_apply_ne' _ hj]
    rw [mult_const, zero_smul]

lemma withPhases_off {D : Set S} (mP : ∀ i, Measurable (P i)) {x : ι → Packet S} (h : ∀ i, ∀ᵐ κ, κ ∉ D → x i κ = 0) (i : ι) : ∀ᵐ κ, κ ∉ D → withPhases T P x i κ = 0 := by
  filter_upwards [h i, coeFn_mult (tame_ph_neg ((mP i).const_mul T)) (x i)] with κ k1 k2 hκ
  rw [withPhases, k2, k1 hκ, mul_zero]

/-- A slowly changing phase. -/
lemma Steady.phase {t lam ℓ : ℝ} (ht : 0 < t) (ℓ0 : 0 ≤ ℓ) {f : Packet S} (h : Steady t lam f) {θ : S → ℝ} (mθ : Measurable θ) (hθ : ∀ κ κ', |θ κ - θ κ'| ≤ ℓ * ‖κ - κ'‖) : Steady t (lam + ℓ * ‖f‖ / t) (Scattering.mult (fun κ => ph (-θ κ)) f) :=
  h.mult ht ℓ0 (tame_ph_neg mθ).meas (fun _ => (norm_ph _).le) fun κ κ' => (norm_ph_sub_le _ _).trans (by rw [neg_sub_neg, abs_sub_comm]; exact hθ κ κ')

end Phases

/-! ## B. The way of a pair -/

/-- **The shifts of a pair** are the sums of those of its atoms. -/
def pairShift (s₁ s₂ : Fin 2 → Space3 → ℝ) (i : Fin 2 × Fin 2) (κ : Both Space3 Space3) : ℝ := s₁ i.1 κ.fst + s₂ i.2 κ.snd

section Shifts

variable {s₁ s₂ : Fin 2 → Space3 → ℝ} {l : ℝ}

lemma SmallShift.nonneg {s : Fin 2 → Space3 → ℝ} (h : SmallShift s l) : 0 ≤ l := (abs_nonneg _).trans (h.size 0 0)

lemma SmallShift.pair_size (h₁ : SmallShift s₁ l) (h₂ : SmallShift s₂ l) (i : Fin 2 × Fin 2) (κ : Both Space3 Space3) : |pairShift s₁ s₂ i κ| ≤ 2 * l := by
  have := abs_add_le (s₁ i.1 κ.fst) (s₂ i.2 κ.snd)
  rw [pairShift]; linarith [h₁.size i.1 κ.fst, h₂.size i.2 κ.snd]

lemma SmallShift.pair_slope (h₁ : SmallShift s₁ l) (h₂ : SmallShift s₂ l) (i : Fin 2 × Fin 2) (κ κ' : Both Space3 Space3) : |pairShift s₁ s₂ i κ - pairShift s₁ s₂ i κ'| ≤ 2 * l * ‖κ - κ'‖ := by
  have n1 : ‖κ.fst - κ'.fst‖ ≤ ‖κ - κ'‖ := by simpa using WithLp.norm_fst_le _ (κ - κ')
  have n2 : ‖κ.snd - κ'.snd‖ ≤ ‖κ - κ'‖ := by simpa using WithLp.norm_snd_le _ (κ - κ')
  have a1 := (h₁.slope i.1 κ.fst κ'.fst).trans (mul_le_mul_of_nonneg_left n1 h₁.nonneg)
  have a2 := (h₂.slope i.2 κ.snd κ'.snd).trans (mul_le_mul_of_nonneg_left n2 h₂.nonneg)
  have e : pairShift s₁ s₂ i κ - pairShift s₁ s₂ i κ' = (s₁ i.1 κ.fst - s₁ i.1 κ'.fst) + (s₂ i.2 κ.snd - s₂ i.2 κ'.snd) := by rw [pairShift, pairShift]; ring
  rw [e]; linarith [abs_add_le (s₁ i.1 κ.fst - s₁ i.1 κ'.fst) (s₂ i.2 κ.snd - s₂ i.2 κ'.snd)]

lemma SmallShift.pair_measurable (h₁ : SmallShift s₁ l) (h₂ : SmallShift s₂ l) (i : Fin 2 × Fin 2) : Measurable (pairShift s₁ s₂ i) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨2 * l, by linarith [h₁.nonneg]⟩) fun κ κ' => by rw [Real.dist_eq, dist_eq_norm]; exact h₁.pair_slope h₂ i κ κ').continuous.measurable

end Shifts

section Way

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {F₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {F₂ : Lasers (Fin 2 ⊕ ρ₂) Space3}

/-- **Two atoms that only get phases on the way.** -/
lemma ShiftedWay.pair {t₀ t₁ : ℝ} (hs : t₀ ≤ t₁) {D₁ D₂ : Set Space3} {s₁ s₂ : Fin 2 → Space3 → ℝ} {z₁ z₂ : ℝ} (h₁ : ShiftedWay F₁ D₁ t₀ t₁ s₁ z₁) (h₂ : ShiftedWay F₂ D₂ t₀ t₁ s₂ z₂) (H₂ : F₂.Hermitian) (d₁ : ∀ i s, F₁.strength i i s = 0) (d₂ : ∀ i s, F₂.strength i i s = 0) (a : Fin 2 × Fin 2) :
    ∃ W, (pairLasers F₁ F₂).Turns (fun _ => WithLp.toLp 2 (0, 0)) t₀ t₁ W ∧ (∀ κ, W t₀ κ = 1) ∧ ∀ κ ∈ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂},
      ‖(WithLp.toLp 2 fun j => W t₁ κ j (rung₂ a) - 1 * liftRung (Matrix.diagonal fun i => ph (-((t₁ - t₀) * pairShift s₁ s₂ i κ))) a j : EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)))‖ ≤ z₁ + z₂ := by
  obtain ⟨W₁, a₁, i₁, n₁⟩ := h₁ a.1
  obtain ⟨W₂, a₂, i₂, n₂⟩ := h₂ a.2
  refine ⟨_, pairLasers_turns a₁ a₂ d₁ d₂, fun κ => ?_, fun κ hκ => ?_⟩
  · ext i j
    obtain ⟨i, i'⟩ := i
    obtain ⟨j, j'⟩ := j
    simp only [Matrix.of_apply, i₁, i₂, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  · have c := a₂.norm_amplitudes_le H₂ (i₂ κ.snd) (.inl a.2) (right_mem_Icc.2 hs)
    have one : ∀ (b : ℂ), ‖b‖ = 1 → ‖vec fun j => b * (Pi.single (.inl a.1) 1 : Fin 2 ⊕ ρ₁ → ℂ) j‖ ≤ 1 := fun b hb => by
      have e : (vec fun j => b * (Pi.single (.inl a.1) 1 : Fin 2 ⊕ ρ₁ → ℂ) j) = b • EuclideanSpace.single (.inl a.1) (1 : ℂ) := by
        ext j; simp [Pi.single_apply]
      rw [e, norm_smul, hb, PiLp.norm_single, norm_one, mul_one]
    refine le_trans (le_of_eq ?_) (norm_product_sub_le (γ := 1) (γ' := 1) (x₀ := fun j => ph (-((t₁ - t₀) * s₁ a.1 κ.fst)) * (Pi.single (.inl a.1) 1 : Fin 2 ⊕ ρ₁ → ℂ) j) (y₀ := fun j => ph (-((t₁ - t₀) * s₂ a.2 κ.snd)) * (Pi.single (.inl a.2) 1 : Fin 2 ⊕ ρ₂ → ℂ) j)
      (by simp only [one_mul]; exact n₁ κ.fst hκ.1) (by simp only [one_mul]; exact n₂ κ.snd hκ.2) c (one _ (norm_ph _)) norm_one)
    congr 2
    funext ⟨j, j'⟩
    have p : ph (-((t₁ - t₀) * pairShift s₁ s₂ a κ)) = ph (-((t₁ - t₀) * s₁ a.1 κ.fst)) * ph (-((t₁ - t₀) * s₂ a.2 κ.snd)) := by rw [← ph_add, pairShift]; congr 1; ring
    obtain ⟨a, a'⟩ := a
    rcases j with j | j <;> rcases j' with j' | j'
    · by_cases h : j = a
      · by_cases h' : j' = a'
        · subst h; subst h'
          simp only [liftRung, rung₂, Sum.elim_inl, Matrix.diagonal_apply_eq, p, Pi.single_eq_same, Matrix.of_apply]; ring
        · simp [liftRung, rung₂, h']
      · simp [liftRung, rung₂, h]
    all_goals simp [liftRung, rung₂]

/-- How a linear map takes a difference apart. -/
lemma linear_split {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (f : V → V') (add : ∀ x y, f (x + y) = f x + f y) (smul : ∀ (c : ℂ) x, f (c • x) = c • f x) (γ : ℂ) (x a b : V) (p e : V') :
    f x - γ • p = f (x - γ • (a + b)) + γ • (f a + ((f b - e) + (-1 : ℂ) • (p - e))) := by
  rw [show x - γ • (a + b) = x + (-γ) • (a + b) by module, add, smul, add]; module

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- The state after the way, in parts that are small. -/
lemma way_split {T : ℝ} (W : Both Space3 Space3 → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ) (P : Fin 2 × Fin 2 → Both Space3 Space3 → ℝ) (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (x₀ y₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (γ₀ : ℂ) :
    turned W c - γ₀ • extend (withPhases T P x₀) = turned W (c - γ₀ • extend x₀) +
      γ₀ • (turned W (extend (x₀ - y₀)) + ((turned W (extend y₀) - extend (withPhases T P y₀)) + (-1 : ℂ) • extend (withPhases T P (x₀ - y₀)))) := by
  have k1 : extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) x₀ = extend (x₀ - y₀) + extend y₀ := by rw [← extend_add, sub_add_cancel]
  rw [withPhases_sub, extend_sub (withPhases T P x₀), k1]
  exact linear_split (turned W) (turned_add _) (turned_smul _) γ₀ c _ _ _ _

/-- What the way does to a pair is one linear map, which makes no wave larger. To a wave `y₀` in the window it only gives the phases of the shifts. -/
lemma exists_way_turn {A B : ℝ} (S : (pairLasers F₁ F₂).Sound A B) (e₁ : F₁.Everywhere) (e₂ : F₂.Everywhere) (H₂ : F₂.Hermitian) (d₁ : ∀ i s, F₁.strength i i s = 0) (d₂ : ∀ i s, F₂.strength i i s = 0)
    {T t₀ t₁ : ℝ} (hs : t₀ ≤ t₁) {D₁ D₂ : Set Space3} {s₁ s₂ : Fin 2 → Space3 → ℝ} (mP : ∀ i, Measurable (pairShift s₁ s₂ i)) {z₁ z₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (h₁ : ShiftedWay F₁ D₁ t₀ t₁ s₁ z₁) (h₂ : ShiftedWay F₂ D₂ t₀ t₁ s₂ z₂) :
    ∃ W : Both Space3 Space3 → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ, (∀ c, (pairLasers F₁ F₂).Moves T t₀ t₁ c → c t₁ = turned W (c t₀)) ∧ (∀ x, sizeOf₂ (turned W x) ≤ sizeOf₂ x) ∧
      ∀ {y₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ a, ∀ᵐ κ : Both Space3 Space3, κ ∉ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂} → y₀ a κ = 0) →
        sizeOf₂ (turned W (extend y₀) - extend (withPhases (t₁ - t₀) (pairShift s₁ s₂) y₀)) ≤ (z₁ + z₂) * ∑ a, ‖y₀ a‖ := by
  have E := pairLasers_everywhere e₁ e₂
  obtain ⟨P, hP⟩ : ∃ P, P = pairShift s₁ s₂ := ⟨_, rfl⟩
  choose W tW W0 cW using fun a : Fin 2 × Fin 2 => h₁.pair hs h₂ H₂ d₁ d₂ a
  have go := fun (a : Fin 2 × Fin 2) {y : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : (pairLasers F₁ F₂).Moves T t₀ t₁ y) => E.eq_turned S.regular S.nonneg measurable_const (tW a) (W0 a) hs h
  have same : ∀ a x, turned (W a t₁) x = turned (W 0 t₁) x := fun a x => by
    obtain ⟨y, hy, y0⟩ := Lasers.solvable S.regular S.switched T hs x
    rw [← y0, ← go a hy, ← go 0 hy]
  have size : ∀ x, sizeOf₂ (turned (W 0 t₁) x) ≤ sizeOf₂ x := fun x => by
    obtain ⟨y, hy, y0⟩ := Lasers.solvable S.regular S.switched T hs x
    have k := hy.sizeOf₂_le S.regular S.hermitian (right_mem_Icc.2 hs)
    rwa [go 0 hy, y0] at k
  refine ⟨W 0 t₁, fun c hc => go 0 hc, size, fun {y₀} hy => ?_⟩
  have hs1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 hs
  have gap := branch_gap_le (θ := fun _ _ => 0) (fun _ => measurable_const) (M := fun a => W a t₁) (M₀ := fun _ κ => Matrix.diagonal fun i => ph (-((t₁ - t₀) * pairShift s₁ s₂ i κ))) (fun a i j => (tW a).tame hs1 i j)
    (fun _ i j => by
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]; exact tame_ph_neg ((mP i).const_mul _)
      · simp only [Matrix.diagonal_apply_ne _ h]; exact tame_const _) (i := id) (G := y₀) hy z0 (γ := 1) cW
  rw [← hP] at gap ⊢
  have parts : (∑ a, Pi.single a (y₀ a) : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) = y₀ := Finset.univ_sum_single y₀
  have parts' : (∑ a, Pi.single (rung₂ a) (y₀ a) : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) = extend y₀ := by
    have k := extend_parts (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun _ : Fin 2 × Fin 2 => fun _ => 0) id y₀
    rw [branchSum_zero, branchSum_zero] at k
    simp only [id] at k
    rw [← k, parts]
  simp only [branchSum_zero, id, same] at gap
  rw [← turned_sum, ← turned_sum, parts, parts', turned_diagonal, one_smul] at gap
  exact gap

/-- **The state of a pair after the way**, for a start that is near a state `x₀` of the ideal pulses. The state `y₀` is close to `x₀` and has its momenta in the window. -/
theorem way_shift_le {A B : ℝ} (S : (pairLasers F₁ F₂).Sound A B) (e₁ : F₁.Everywhere) (e₂ : F₂.Everywhere) (H₂ : F₂.Hermitian) (d₁ : ∀ i s, F₁.strength i i s = 0) (d₂ : ∀ i s, F₂.strength i i s = 0)
    {T t₀ t₁ : ℝ} (hs : t₀ ≤ t₁) {D₁ D₂ : Set Space3} {s₁ s₂ : Fin 2 → Space3 → ℝ} (mP : ∀ i, Measurable (pairShift s₁ s₂ i)) {z₁ z₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (h₁ : ShiftedWay F₁ D₁ t₀ t₁ s₁ z₁) (h₂ : ShiftedWay F₂ D₂ t₀ t₁ s₂ z₂)
    {c : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hc : (pairLasers F₁ F₂).Moves T t₀ t₁ c) (x₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) {y₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hy : ∀ a, ∀ᵐ κ : Both Space3 Space3, κ ∉ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂} → y₀ a κ = 0) {γ₀ : ℂ} (g₀ : ‖γ₀‖ = 1) :
    sizeOf₂ (c t₁ - γ₀ • extend (withPhases (t₁ - t₀) (pairShift s₁ s₂) x₀)) ≤ sizeOf₂ (c t₀ - γ₀ • extend x₀) + 2 * sizeOf₂ (x₀ - y₀) + (z₁ + z₂) * ∑ a, ‖y₀ a‖ := by
  obtain ⟨W, go, size, gap⟩ := exists_way_turn (T := T) S e₁ e₂ H₂ d₁ d₂ hs mP z0 h₁ h₂
  have gap := gap hy
  obtain ⟨P, hP⟩ : ∃ P, P = pairShift s₁ s₂ := ⟨_, rfl⟩
  rw [← hP] at gap ⊢
  rw [go c hc, way_split _ P (c t₀) x₀ y₀ γ₀]
  refine (sizeOf₂_add_le _ _).trans ?_
  rw [sizeOf₂_smul, g₀, one_mul]
  have q1 := sizeOf₂_add_le (turned (W) (extend (x₀ - y₀))) ((turned (W) (extend y₀) - extend (withPhases (t₁ - t₀) P y₀)) + (-1 : ℂ) • extend (withPhases (t₁ - t₀) P (x₀ - y₀)))
  have q2 := sizeOf₂_add_le (turned (W) (extend y₀) - extend (withPhases (t₁ - t₀) P y₀)) ((-1 : ℂ) • extend (withPhases (t₁ - t₀) P (x₀ - y₀)))
  rw [sizeOf₂_smul, norm_neg, norm_one, one_mul, sizeOf₂_extend, sizeOf₂_withPhases (by rw [hP]; exact mP)] at q2
  have q3 := size (extend (x₀ - y₀))
  rw [sizeOf₂_extend] at q3
  linarith [size (c t₀ - γ₀ • extend x₀)]

end Way

end PhyslibColdAtoms.Scattering
