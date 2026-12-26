/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LightAtom

/-!
# An atom in beams of light and in the quantum field of all other light

## Overview

An excited atom emits photons. This file adds the modes of the light field that hold these photons, any finite number of them, with a momentum, a frequency and a coupling for each. The field starts empty. An atom that has emitted a photon
recoils, may take the photon back, and feels the beams as before, so that it can emit again.

## Key results

* `FieldModes` : the modes of the field.
* `FieldModes.emit` : the matrix elements for the emission of a photon, with the factor `√(n + 1)`.
* `FieldModes.around` : the energies and couplings of all states of the atom with photons, `FieldModes.around_oneAtom`.
* `FieldModes.passOn` : **the excited atom in the empty field goes on to others at most at the rate `√(∑ |g_k|²)`**.
* `atomInField` : a flying atom in the beams of light and in the field.

## Hypotheses

A finite number of modes with at most `N` photons in each, the rotating-wave approximation, and plane waves for the modes. The rate `√(∑ |g_k|²)` isn't the decay rate of the excited state, which it may exceed by far: it bounds how fast the
excited state can change at all.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. The field -/

/-- **Modes of the light field**: the momentum of a photon in each, how far its frequency is above the resonance of the atom, and the coupling to the atom. -/
structure FieldModes (K : Type) where
  momentum : K → Space3
  offset : K → ℝ
  g : K → ℂ

/-- The numbers of photons in the modes, at most `N` in each. -/
abbrev Photons (K : Type) (N : ℕ) : Type := K → Fin (N + 1)

variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}

/-- `n'` has one photon more than `n`, in the mode `k`. -/
def Added (k : K) (n' n : Photons K N) : Prop := ∀ j, (n' j : ℕ) = n j + if j = k then 1 else 0

instance (k : K) (n' n : Photons K N) : Decidable (Added k n' n) := by unfold Added; infer_instance

omit [Fintype K] in
lemma Added.unique_mode {k k' : K} {n' n : Photons K N} (h : Added k n' n) (h' : Added k' n' n) : k = k' := by
  by_contra c
  have h1 := h k
  have h2 := h' k
  rw [ite_eq_left rfl] at h1
  rw [ite_eq_right c] at h2
  omega

omit [Fintype K] in
lemma Added.unique_state {k : K} {n' n'' n : Photons K N} (h : Added k n' n) (h' : Added k n'' n) : n' = n'' :=
  funext fun j => Fin.ext ((h j).trans (h' j).symm)

omit [Fintype K] in
lemma not_added_self (k : K) (n : Photons K N) : ¬Added k n n := fun h => by
  have := h k
  rw [ite_eq_left rfl] at this
  omega

namespace FieldModes

variable (M : FieldModes K)

/-- **The emission of a photon**: the matrix element from the numbers `n` to the numbers `n'`. -/
noncomputable def emit (n' n : Photons K N) : ℂ := ∑ k, if Added k n' n then conj (M.g k) * (√((n k : ℕ) + 1) : ℝ) else 0

lemma emit_self (n : Photons K N) : M.emit n n = 0 := Finset.sum_eq_zero fun k _ => ite_eq_right (not_added_self k n)

/-- How fast an excited atom in the empty field can change. -/
noncomputable def rate : ℝ := √(∑ k, ‖M.g k‖ ^ 2)

omit [DecidableEq K] in
lemma rate_nonneg : 0 ≤ M.rate := Real.sqrt_nonneg _

/-- The total rate into the states with one photon. -/
lemma sum_emit_le : ∑ n' : Photons K N, ‖M.emit n' 0‖ ^ 2 ≤ M.rate ^ 2 := by
  have one : ∀ n' : Photons K N, ‖M.emit n' 0‖ ^ 2 ≤ ∑ k, if Added k n' 0 then ‖M.g k‖ ^ 2 else 0 := fun n' => by
    by_cases h : ∃ k, Added k n' 0
    · obtain ⟨k, hk⟩ := h
      have o : ∀ j, j ≠ k → ¬Added j n' 0 := fun j hj h' => hj (h'.unique_mode hk)
      rw [emit, Finset.sum_eq_single k (fun j _ hj => ite_eq_right (o j hj)) (fun h => absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single k (fun j _ hj => ite_eq_right (o j hj)) (fun h => absurd (Finset.mem_univ k) h), ite_eq_left hk, ite_eq_left hk]
      simp
    · push Not at h
      rw [emit, Finset.sum_eq_zero fun k _ => ite_eq_right (h k)]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  refine (Finset.sum_le_sum fun n' _ => one n').trans ?_
  rw [Finset.sum_comm, rate, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  exact Finset.sum_le_sum fun k _ => sum_ite_le_of_unique (fun n' n'' h h' => h.unique_state h') (by positivity)

end FieldModes

/-! ## B. The atom with photons -/

/-- **The states of an atom that aren't in the plain ladder**: the excited atom on the rungs `X` with any photons, and the atom in its ground state on the rungs `Γ` with at least one photon. -/
abbrev Dressed (X Γ K : Type) (N : ℕ) : Type := (X × Photons K N) ⊕ (Γ × {n : Photons K N // n ≠ 0})

variable {X Γ : Type} (x : X → ℤ) (γ : Γ → ℤ)

/-- The beams reach the excited states without photons from the plain ladder. -/
def dressedRung : Dressed X Γ K N → Option ℤ := Sum.elim (fun e => if e.2 = 0 then some (x e.1) else none) fun _ => none

namespace FieldModes

variable (M : FieldModes K)

/-- The momentum that an atom has got from the photons: one from the first beam for each that it has emitted, less those of the emitted photons. -/
noncomputable def recoiled (photon : Space3) (n : Photons K N) : Space3 := ∑ k, ((n k : ℕ) : ℝ) • (photon - M.momentum k)

/-- The energy of the photons over `ħ`, in the frame that turns with the light, `D` above the resonance. -/
noncomputable def photonEnergy (D : ℝ) (n : Photons K N) : ℝ := ∑ k, ((n k : ℕ) : ℝ) * (M.offset k - D)

/-- The energies of all states over `ħ`. -/
noncomputable def energies (A : FlyingAtom) (photon : Space3) (D : ℝ) : Dressed X Γ K N → Space3 → ℝ :=
  Sum.elim (fun e κ => A.c * ‖κ + A.p + (x e.1 : ℝ) • (A.p' - A.p) + photon + M.recoiled photon e.2‖ ^ 2 - x e.1 * A.freq - D + M.photonEnergy D e.2)
    fun a κ => A.c * ‖κ + A.p + (γ a.1 : ℝ) • (A.p' - A.p) + M.recoiled photon a.2.1‖ ^ 2 - γ a.1 * A.freq + M.photonEnergy D a.2.1

/-- The coupling of the excited atom `e` to the atom `a` in its ground state: by the beams when the photons stay, and by the emission of a photon on the same rung. -/
noncomputable def link (F : LightFields) (φ₁ φ₂ T s₀ s : ℝ) (e : X × Photons K N) (a : Γ × {n : Photons K N // n ≠ 0}) : ℂ :=
  (if e.2 = a.2.1 then F.amp φ₁ φ₂ (x e.1) (γ a.1) * ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) else 0) + if γ a.1 = x e.1 then conj (M.emit a.2.1 e.2) else 0

/-- **All that couples these states to each other**: the pulse with the profile `h` of the fields, and the emission of photons, which goes on at all times and is the same everywhere. -/
noncomputable def around (F : LightFields) (φ₁ φ₂ T s₀ : ℝ) (h : Space3 → ℝ) (A : FlyingAtom) (photon : Space3) (D : ℝ) : Lasers (Dressed X Γ K N) Space3 where
  energy := M.energies x γ A photon D
  strength i j s :=
    match i, j with
    | .inl e, .inr a => M.link x γ F φ₁ φ₂ T s₀ s e a
    | .inr a, .inl e => conj (M.link x γ F φ₁ φ₂ T s₀ s e a)
    | _, _ => 0
  profile i j v :=
    match i, j with
    | .inl e, .inr a => ((if e.2 = a.2.1 then h v else 1 : ℝ) : ℂ)
    | .inr a, .inl e => ((if e.2 = a.2.1 then h v else 1 : ℝ) : ℂ)
    | _, _ => 0

variable {x γ} {F : LightFields} {φ₁ φ₂ T s₀ : ℝ} {h : Space3 → ℝ} {A : FlyingAtom} {photon : Space3} {D : ℝ}

/-- **These are proper lasers** for any beams with a bounded profile. -/
lemma around_oneAtom [Fintype X] [Fintype Γ] {B : ℝ} (hB : 1 ≤ B) (ch : Continuous h) (hh : ∀ v, |h v| ≤ B) : ∃ A₀, (M.around (N := N) x γ F φ₁ φ₂ T s₀ h A photon D).OneAtom A₀ B := by
  have B0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (F.continuous_shape.continuousOn (s := Icc 0 T))
  have pulse : ∀ s, ‖((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ)‖ ≤ |C| := fun s => by
    rw [Complex.norm_real]
    split_ifs with hs
    · have h2 := hC (s - s₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [norm_div, Real.norm_ofNat]
      have := le_abs_self C
      linarith [norm_nonneg (F.shape (s - s₀))]
    · simp
  have b : ∀ (e : X × Photons K N) (a : Γ × {n : Photons K N // n ≠ 0}) s, ‖M.link x γ F φ₁ φ₂ T s₀ s e a‖ ≤ ‖F.amp φ₁ φ₂ (x e.1) (γ a.1)‖ * |C| + ‖M.emit a.2.1 e.2‖ := fun e a s => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases c : e.2 = a.2.1
      · rw [ite_eq_left c, norm_mul]; exact mul_le_mul_of_nonneg_left (pulse s) (norm_nonneg _)
      · rw [ite_eq_right c, norm_zero]; positivity
    · by_cases c : γ a.1 = x e.1
      · rw [ite_eq_left c, RCLike.norm_conj]
      · rw [ite_eq_right c, norm_zero]; positivity
  obtain ⟨A₁, hA₁⟩ := Finite.exists_le fun y : (X × Photons K N) × (Γ × {n : Photons K N // n ≠ 0}) => ‖F.amp φ₁ φ₂ (x y.1.1) (γ y.2.1)‖ * |C| + ‖M.emit y.2.2.1 y.1.2‖
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = max A₁ 0 := ⟨_, rfl⟩
  have A0 : 0 ≤ A₀ := by rw [hA₀]; exact le_max_right _ _
  have b' : ∀ (e : X × Photons K N) (a : Γ × {n : Photons K N // n ≠ 0}) s, ‖M.link x γ F φ₁ φ₂ T s₀ s e a‖ ≤ A₀ := fun e a s => by
    rw [hA₀]; exact ((b e a s).trans (hA₁ (e, a))).trans (le_max_left _ _)
  have p : ∀ (q : Prop) [Decidable q] v, ‖((if q then h v else 1 : ℝ) : ℂ)‖ ≤ B := fun q _ v => by
    rw [Complex.norm_real]
    split_ifs
    · exact hh v
    · simpa using hB
  have cp : ∀ (q : Prop) [Decidable q], Continuous fun v => ((if q then h v else 1 : ℝ) : ℂ) := fun q _ => by split_ifs <;> fun_prop
  refine ⟨A₀, ⟨⟨⟨fun i => ?_, fun i j => ?_, fun i j s => ?_, fun i j v => ?_⟩, A0, fun i j s v => ?_, ?_⟩, B0, fun i s => ?_⟩⟩
  · rcases i with i | i <;> simp only [around, energies, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  · rcases i with i | i <;> rcases j with j | j <;> simp only [around] <;> first | exact cp _ | fun_prop
  · rcases i with i | i <;> rcases j with j | j <;> simp only [around, norm_zero, RCLike.norm_conj] <;> first | exact A0 | exact b' _ _ s
  · rcases i with i | i <;> rcases j with j | j <;> simp only [around, norm_zero] <;> first | exact B0 | exact p _ v
  · rcases i with i | i <;> rcases j with j | j <;> simp only [around, map_mul, Complex.conj_conj, Complex.conj_ofReal, map_zero]
  · have sw : Lasers.Switched fun s => fun (e : X × Photons K N) (a : Γ × {n : Photons K N // n ≠ 0}) => M.link x γ F φ₁ φ₂ T s₀ s e a :=
      (Lasers.switched_cut (p := fun s => F.shape (s - s₀) / 2) ((F.continuous_shape.comp (by fun_prop)).div_const 2) s₀ (s₀ + T)).map
        (u := fun y : ℝ => fun (e : X × Photons K N) (a : Γ × {n : Photons K N // n ≠ 0}) => (if e.2 = a.2.1 then F.amp φ₁ φ₂ (x e.1) (γ a.1) * (y : ℂ) else 0) + if γ a.1 = x e.1 then conj (M.emit a.2.1 e.2) else 0)
        (continuous_pi fun e => continuous_pi fun a => by split_ifs <;> fun_prop)
    refine sw.map (u := fun (f : X × Photons K N → Γ × {n : Photons K N // n ≠ 0} → ℂ) (i j : Dressed X Γ K N) => match i, j with
      | .inl e, .inr a => f e a
      | .inr a, .inl e => conj (f e a)
      | _, _ => 0) ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases i with i | i <;> rcases j with j | j <;> dsimp only <;> fun_prop
  · rcases i with i | i <;> rfl

/-- An excited atom in the empty field emits one photon and stays on its rung. -/
lemma through_around [Fintype X] [Fintype Γ] (s : ℝ) (v : Space3) {y : Dressed X Γ K N → ℂ} (hy : ∀ e, dressedRung x e = none → y e = 0) (i : Dressed X Γ K N) :
    through (fun i j : Dressed X Γ K N => (M.around x γ F φ₁ φ₂ T s₀ h A photon D).strength i j s * (M.around x γ F φ₁ φ₂ T s₀ h A photon D).profile i j v) y i =
      Sum.elim (fun _ => 0) (fun a => -Complex.I * (M.emit a.2.1 0 * ∑ b : X, if γ a.1 = x b then y (.inl (b, 0)) else 0)) i := by
  have right : ∀ a, y (.inr a) = 0 := fun a => hy _ rfl
  have left : ∀ b (n : Photons K N), n ≠ 0 → y (.inl (b, n)) = 0 := fun b n hn => hy _ (by simp [dressedRung, hn])
  rw [through, Fintype.sum_sum_type]
  simp only [right, mul_zero, Finset.sum_const_zero, add_zero]
  rcases i with i | a
  · simp [around]
  · rw [Sum.elim_inr, Fintype.sum_prod_type]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (0 : Photons K N) (fun n _ hn => by rw [left b n hn, mul_zero]) fun h => absurd (Finset.mem_univ _) h]
    have ne : ¬(0 : Photons K N) = a.2.1 := fun h => a.2.2 h.symm
    simp only [around, link, ite_eq_right ne, zero_add]
    split_ifs <;> simp

/-- **How fast the excited atom goes on to other states.** In the empty field it can only emit one photon, and this changes its amplitude at most at the rate `√(∑ |g_k|²)`. -/
lemma passOn [Fintype X] [Fintype Γ] (inj : Function.Injective γ) (injx : Function.Injective x) (s : ℝ) (v : Space3) :
    PassOn (dressedRung x) (fun i j : Dressed X Γ K N => (M.around x γ F φ₁ φ₂ T s₀ h A photon D).strength i j s * (M.around x γ F φ₁ φ₂ T s₀ h A photon D).profile i j v) M.rate := fun y hy => by
  obtain ⟨z, hz⟩ : ∃ z : X → ℂ, z = fun b => y (.inl (b, 0)) := ⟨_, rfl⟩
  have one : ∀ a, ‖∑ b, if γ a = x b then z b else 0‖ ^ 2 ≤ ∑ b, if γ a = x b then ‖z b‖ ^ 2 else 0 := fun a => by
    by_cases h : ∃ b, γ a = x b
    · obtain ⟨b, hb⟩ := h
      have o : ∀ j, j ≠ b → ¬γ a = x j := fun j hj h' => hj (injx (h'.symm.trans hb))
      rw [Finset.sum_eq_single b (fun j _ hj => ite_eq_right (o j hj)) (fun h => absurd (Finset.mem_univ b) h),
        Finset.sum_eq_single b (fun j _ hj => ite_eq_right (o j hj)) (fun h => absurd (Finset.mem_univ b) h), ite_eq_left hb, ite_eq_left hb]
    · push Not at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (h k)]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  have two : ∑ a, ‖∑ b, if γ a = x b then z b else 0‖ ^ 2 ≤ ∑ b, ‖z b‖ ^ 2 := by
    refine (Finset.sum_le_sum fun a _ => one a).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun b _ => sum_ite_le_of_unique (fun a a' h h' => inj (h.trans h'.symm)) (by positivity)
  have three : ∑ b, ‖z b‖ ^ 2 ≤ ∑ i, ‖y i‖ ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, hz]
    have p : 0 ≤ ∑ a : Γ × {n : Photons K N // n ≠ 0}, ‖y (.inr a)‖ ^ 2 := by positivity
    have q : ∀ b : X, ‖y (.inl (b, 0))‖ ^ 2 ≤ ∑ n : Photons K N, ‖y (.inl (b, n))‖ ^ 2 := fun b => Finset.single_le_sum (f := fun n : Photons K N => ‖y (.inl (b, n))‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ 0)
    linarith [Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => q b]
  have four : ∑ n : {n : Photons K N // n ≠ 0}, ‖M.emit n.1 0‖ ^ 2 ≤ M.rate ^ 2 := by
    refine le_trans ?_ (M.sum_emit_le (N := N))
    rw [← Finset.sum_subtype (Finset.univ.filter fun n : Photons K N => n ≠ 0) (by simp) fun n => ‖M.emit n 0‖ ^ 2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  rw [norm_vec, norm_vec, ← Real.sqrt_sq M.rate_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  simp only [M.through_around s v hy]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, norm_mul, norm_neg, Complex.norm_I, one_mul, mul_pow]
  rw [Fintype.sum_prod_type_right]
  have z' : ∀ b, y (.inl (b, 0)) = z b := fun b => by rw [hz]
  simp only [z', ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact mul_le_mul four (two.trans three) (by positivity) (sq_nonneg _)

omit [DecidableEq K] in
/-- Without photons there is no recoil and no energy from them. -/
lemma empty_field (photon : Space3) (D : ℝ) : M.recoiled photon (0 : Photons K N) = 0 ∧ M.photonEnergy D (0 : Photons K N) = 0 := by
  simp [recoiled, photonEnergy]

end FieldModes

omit [DecidableEq K] in
/-- The field changes nothing in the rungs. -/
lemma Rungs.dressed {ρ : Type} {r : ρ → ℤ} (R : Rungs r fun b => some (x b)) : Rungs r (dressedRung (Γ := Γ) (K := K) (N := N) x) := by
  have start : ∀ {n : ℤ}, (∃ b, some (x b) = some n) → ∃ e, dressedRung (Γ := Γ) (K := K) (N := N) x e = some n := fun ⟨b, hb⟩ => ⟨.inl (b, 0), by simpa [dressedRung] using hb⟩
  refine ⟨R.near, R.other, fun e e' n h h' => ?_, start R.below, start R.zero, start R.one⟩
  have one : ∀ e : Dressed X Γ K N, dressedRung x e = some n → ∃ b, e = .inl (b, 0) ∧ x b = n := fun e he => by
    rcases e with ⟨b, k⟩ | a
    · by_cases h0 : k = 0
      · subst h0; exact ⟨b, rfl, by simpa [dressedRung] using he⟩
      · simp [dressedRung, h0] at he
    · simp [dressedRung] at he
  obtain ⟨b, rfl, hb⟩ := one e h
  obtain ⟨b', rfl, hb'⟩ := one e' h'
  rw [R.far b b' n (by rw [hb]) (by rw [hb'])]

/-- **A flying atom in the beams of light and in the quantum field.** The pulses are made of the beams `mirror` and `split`. The excited atom emits photons into the modes `M`, at all times during the two pulses and between their end and the end of
the times that `InTime` gives. -/
noncomputable def atomInField {ρ : Type} {r : ρ → ℤ} (A : FlyingAtom) (M : FieldModes K) (N : ℕ) (γ : Γ → ℤ) (photon : Space3) (mirror split : LightFields) (same : split.D = mirror.D) (R : Rungs r fun b => some (x b))
    (mirror_eq : ∀ s, A.mirror.strength s = mirror.w₁ * mirror.w₂ * mirror.shape s ^ 2 / (2 * |mirror.D|)) (split_eq : ∀ s, A.split.strength s = split.w₁ * split.w₂ * split.shape s ^ 2 / (2 * |split.D|)) :
    LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x) where
  photon := photon
  mirror := mirror
  split := split
  same := same
  rungs := R.dressed
  mirror_eq := mirror_eq
  split_eq := split_eq
  around := M.around x γ mirror A.χ 0 A.mirror.duration 0 (fun v => √(A.mirrorProfile v)) A photon mirror.D
  around' φ := M.around x γ split (φ + A.freq * A.delay) 0 A.split.duration (A.mirror.duration + A.delay) (fun v => √(A.splitProfile v)) A photon mirror.D
  energy_eq _ := rfl
  free e := by
    rcases e with e | a
    · obtain ⟨b, c, h⟩ := FlyingAtom.kinetic₁_shift A.c (A.p + (x e.1 : ℝ) • (A.p' - A.p) + photon + M.recoiled photon e.2) (-(x e.1 * A.freq) - mirror.D + M.photonEnergy mirror.D e.2)
      refine ⟨b, c, fun κ => Eq.trans ?_ (h κ)⟩
      change A.c * ‖κ + A.p + (x e.1 : ℝ) • (A.p' - A.p) + photon + M.recoiled photon e.2‖ ^ 2 - x e.1 * A.freq - mirror.D + M.photonEnergy mirror.D e.2 = _
      simp only [← add_assoc]; ring
    · obtain ⟨b, c, h⟩ := FlyingAtom.kinetic₁_shift A.c (A.p + (γ a.1 : ℝ) • (A.p' - A.p) + M.recoiled photon a.2.1) (-(γ a.1 * A.freq) + M.photonEnergy mirror.D a.2.1)
      refine ⟨b, c, fun κ => Eq.trans ?_ (h κ)⟩
      change A.c * ‖κ + A.p + (γ a.1 : ℝ) • (A.p' - A.p) + M.recoiled photon a.2.1‖ ^ 2 - γ a.1 * A.freq + M.photonEnergy mirror.D a.2.1 = _
      simp only [← add_assoc]; ring
  excited e k he κ := by
    rcases e with ⟨b, n⟩ | a
    · by_cases h0 : n = 0
      · subst h0
        have hk : x b = k := by simpa [dressedRung] using he
        obtain ⟨e1, e2⟩ := M.empty_field (N := N) photon mirror.D
        change A.c * ‖κ + A.p + (x b : ℝ) • (A.p' - A.p) + photon + M.recoiled photon 0‖ ^ 2 - x b * A.freq - mirror.D + M.photonEnergy mirror.D 0 = _
        rw [e1, e2, hk, add_zero, add_zero]
      · simp [dressedRung, h0] at he
    · simp [dressedRung] at he

/-- The atom `ℓ` is in the quantum field with the modes `M` and at most `N` photons in each, on the rungs `x` when it is excited and `γ` when it is not. The first beam gives it the momentum `photon`. -/
def LightAtom.InField {ρ : Type} {r : ρ → ℤ} {A : FlyingAtom} {N : ℕ} {x : X → ℤ} (ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)) (M : FieldModes K) (γ : Γ → ℤ) (photon : Space3) : Prop :=
  ∃ (mirror split : LightFields) (same : _) (R : _) (h : _) (h' : _), ℓ = atomInField x A M N γ photon mirror split same R h h'

end PhyslibColdAtoms.Scattering
