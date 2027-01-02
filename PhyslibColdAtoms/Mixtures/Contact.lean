/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.FixedPopulations
import PhyslibColdAtoms.Condensate.PairHamiltonian
import PhyslibQuantumMechanics.ManyParticles.CollisionTransition

/-!
# Contact scattering between a boson and a fermion in a periodic box

## Overview

Consider two occupation kets differing by the transfer of a boson from `p` to `q`
and a fermion from `k` to `l`. The occupations identify all four labels, so only
one term of the full Hamiltonian can contribute to the matrix element. A contact
interaction of strength `g` then gives the plane-wave matrix element `g / Ω` at
equal total momentum, together with the occupation factors and the fermionic sign.

## Key results

* `matrix_element` isolates the unique transition in the full one-body and two-body sum.
* `blocked` gives zero for a forbidden transfer before summing over the modes.
* `normSq_term` includes the occupation factors `n_p (1 + n_q) f_k (1 - f_l)`.
* `normSq_matrix` gives the squared matrix element for an allowed occupation change.
* `normSq_single` specialises the result to one particle of each kind.

## Hypotheses

The two sets of modes are finite. Integer vectors label the plane waves in a common
periodic box of positive volume. For an orthonormal plane-wave basis choose distinct
wave vectors within each species. The algebraic identities also hold if these labels
repeat. The real contact coupling is given. No continuum limit is taken.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {B F : Type*} [DecidableEq B] [LinearOrder F] {p q : B} {k l : F}

/-- A change in each species identifies the incoming and outgoing modes uniquely.
The original ket has both particles available and the new fermion mode is vacant. -/
theorem unique_transfer (i : Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
    (hk : k ∈ i.1) (hl : l ∉ i.1) {p' q' : B} {k' l' : F}
    (h : Fock.collisionLabel i p q k l = Fock.collisionLabel i p' q' k' l') :
    (q', l') = (q, l) ∧ (p', k') = (p, k) := by
  have hb (r : B) := congrArg (fun j : Label B F => j.2 r) h
  have hq : q' = q := by
    by_contra hq
    specialize hb q
    simp [Fock.collisionLabel, Finsupp.single_apply, hpq, hq] at hb
    omega
  have hpin : p' = p := by
    by_contra hpin
    specialize hb p
    simp [Fock.collisionLabel, hq, hpq.symm, hpin] at hb
    omega
  have hf : insert l (i.1.erase k) = insert l' (i.1.erase k') := congrArg Prod.fst h
  have hlout : l' = l := by
    have hm : l ∈ insert l' (i.1.erase k') := hf ▸ Finset.mem_insert_self _ _
    exact ((Finset.mem_insert.mp hm).resolve_right (fun h => hl (Finset.mem_of_mem_erase h))).symm
  have hkin : k' = k := by
    have hkl : k ≠ l := fun e => hl (e ▸ hk)
    by_contra hkin
    have hm : k ∈ insert l' (i.1.erase k') :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hkin, hk⟩)
    rw [← hf] at hm
    simp [hkl] at hm
  exact ⟨Prod.ext hq hlout, Prod.ext hpin hkin⟩

/-- A missing incoming atom or a filled, distinct fermion destination kills the
specified term. Other terms may still act on this ket. -/
theorem blocked (i : Label B F) (q : B) (hkl : k ≠ l)
    (h : i.2 p = 0 ∨ k ∉ i.1 ∨ l ∈ i.1) (c : ℂ) :
    c • Fock.modes.collision p q k l (Fock.ket i) = 0 := by
  rw [Fock.modes.collision_eq_zero (Fock.hasNumbers_ket i) (Fock.isFilled_ket i) q hkl h,
    smul_zero]

private theorem other_transfer (i : Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
    (hk : k ∈ i.1) (hl : l ∉ i.1) {p' q' : B} {k' l' : F}
    (hne : ¬ ((q', l') = (q, l) ∧ (p', k') = (p, k))) :
    ⟪Fock.ket (Fock.collisionLabel i p q k l),
      Fock.modes.collision p' q' k' l' (Fock.ket i)⟫_ℂ = 0 := by
  have h : Fock.collisionLabel i p q k l ≠ Fock.collisionLabel i p' q' k' l' :=
    fun e => hne (unique_transfer i hpq hp hk hl e)
  unfold Fock.collisionLabel at h
  by_cases hk' : k' ∈ i.1
  · by_cases hl' : l' ∈ i.1.erase k' <;>
      simp only [MixedModes.collision, Fock.modes, mul_apply_eq_comp, Fock.lower, Fock.empty,
        Fock.fill, Fock.raise, Fock.op_ket, map_smul, hk', hl', ite_true, ite_false, smul_zero,
        map_zero, inner_zero_right, inner_smul_right, Fock.inner_ket, Fock.collisionLabel,
        ite_eq_right h, mul_zero]
  · simp [MixedModes.collision, Fock.modes, Fock.lower, Fock.empty, hk']

variable [Fintype B] [Fintype F]

private theorem mixed_entry (A : Matrix (B × F) (B × F) ℂ) (i : Label B F)
    (hpq : p ≠ q) (hp : i.2 p ≠ 0) (hk : k ∈ i.1) (hl : l ∉ i.1) :
    ⟪Fock.ket (Fock.collisionLabel i p q k l),
      block A (createTwo Fock.raise Fock.fill) (removeTwo Fock.lower Fock.empty) (Fock.ket i)⟫_ℂ =
      CollisionTransition.matrixElement i p q k l (A (q, l) (p, k)) := by
  simp only [block, LinearMap.sum_apply, inner_sum, LinearMap.smul_apply, inner_smul_right]
  rw [Finset.sum_eq_single_of_mem (q, l) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (p, k) (Finset.mem_univ _)]
    · rw [CollisionTransition.matrixElement, inner_smul_right]
      rfl
    · rintro ⟨p', k'⟩ _ hne
      exact mul_eq_zero_of_right _ (other_transfer i hpq hp hk hl
        (p' := p') (q' := q) (k' := k') (l' := l) fun h => hne h.2)
  · rintro ⟨q', l'⟩ _ hne
    refine Finset.sum_eq_zero fun ⟨p', k'⟩ _ => ?_
    exact mul_eq_zero_of_right _ (other_transfer i hpq hp hk hl
      (p' := p') (q' := q') (k' := k') (l' := l') fun h => hne h.1)

omit [DecidableEq B] [LinearOrder F] [Fintype B] [Fintype F] in
private theorem inner_block_zero {α : Type*} [Fintype α] (A : Matrix α α ℂ)
    (C D : α → Module.End ℂ (Fock B F)) (x y : Fock B F)
    (h : ∀ a b, ⟪y, C a (D b x)⟫_ℂ = 0) : ⟪y, block A C D x⟫_ℂ = 0 := by
  simp [block, LinearMap.sum_apply, inner_sum, inner_smul_right, mul_apply_eq_comp, h]

/-- **One term survives in the full sum.** Between two kets with an allowed
change of mode in each species, all one-body and identical-particle terms vanish.
Exactly one entry of the mixed matrix can contribute. No symmetry is needed. -/
theorem matrix_element (V : Coefficients B F) (i : Label B F)
    (hpq : p ≠ q) (hp : i.2 p ≠ 0) (hk : k ∈ i.1) (hl : l ∉ i.1) :
    ⟪Fock.ket (Fock.collisionLabel i p q k l), V.hamiltonian (Fock.ket i)⟫_ℂ =
      CollisionTransition.matrixElement i p q k l (V.bf (q, l) (p, k)) := by
  let M := (Fock.modes : MixedModes B F (Fock B F))
  let j := Fock.collisionLabel i p q k l
  have hb {v : Fock B F} (h : M.fermi.IsFilled v i.1) : ⟪Fock.ket j, v⟫_ℂ = 0 :=
    (Fock.isFilled_ket j).inner_eq_zero_of_mem h (Finset.mem_insert_self _ _) hl
  have hf {v : Fock B F} (h : M.bose.HasNumbers v i.2) : ⟪Fock.ket j, v⟫_ℂ = 0 := by
    apply (Fock.hasNumbers_ket j).inner_eq_zero_of_ne h (p := q)
    simp [j, Fock.collisionLabel, hpq]
  have h₁ := Fock.isFilled_ket i
  have h₂ := Fock.hasNumbers_ket i
  simp only [Coefficients.hamiltonian, LinearMap.add_apply, inner_add_right]
  rw [mixed_entry V.bf i hpq hp hk hl,
    inner_block_zero V.boson Fock.raise Fock.lower _ _ (fun a b =>
      hb (M.isFilled_cre (M.isFilled_ann h₁ b) a)),
    inner_block_zero V.fermion Fock.fill Fock.empty _ _ (fun a b =>
      hf (M.hasNumbers_cre (M.hasNumbers_ann h₂ b) a)),
    inner_block_zero V.bb (createTwo Fock.raise Fock.raise) (removeTwo Fock.lower Fock.lower)
      _ _ (fun a b => hb (M.isFilled_cre (M.isFilled_cre
        (M.isFilled_ann (M.isFilled_ann h₁ b.1) b.2) a.2) a.1)),
    inner_block_zero V.ff (createTwo Fock.fill Fock.fill) (removeTwo Fock.empty Fock.empty)
      _ _ (fun a b => hf (M.hasNumbers_cre (M.hasNumbers_cre
        (M.hasNumbers_ann (M.hasNumbers_ann h₂ b.1) b.2) a.2) a.1))]
  simp

section Box

open PairHamiltonian MeasureTheory

variable {ι : Type*} [Fintype ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ}

/-- Use Haar measure of mass one on each coordinate of the unit torus. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The full contact interaction between the two species. The four plane waves
are evaluated at a common position. Multiplication by the volume `Ω` converts
the unit-torus integral to the box integral. Each mixed pair occurs once. -/
def interaction (Ω : ℝ) : Coefficients B F :=
  ⟨0, 0, 0, Matrix.of (fun a b : B × F =>
    (g : ℂ) * ((Ω : ℂ) * ∫ x, conj (planeWave Ω (P a.1) x) *
      conj (planeWave Ω (K a.2) x) * (planeWave Ω (P b.1) x * planeWave Ω (K b.2) x))), 0⟩

variable [DecidableEq ι]

omit [DecidableEq B] [LinearOrder F] [Fintype B] [Fintype F] in
/-- The plane-wave overlap gives momentum conservation and a coupling `g / Ω`
for the allowed transfers. The particles belong to different species. -/
theorem coefficient (hΩ : 0 < Ω) (p q : B) (k l : F) :
    (interaction P K g Ω).bf (q, l) (p, k) =
      if P q + K l = P p + K k then ((g / Ω : ℝ) : ℂ) else 0 := by
  rw [interaction]
  simp only [Matrix.of_apply]
  erw [contact_element hΩ]
  split <;> simp [div_eq_mul_inv]

omit [DecidableEq B] [LinearOrder F] [Fintype B] [Fintype F] in
/-- The real contact coupling gives a Hermitian matrix. -/
theorem hermitian (hΩ : 0 < Ω) : (interaction P K g Ω).Hermitian := by
  refine ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero,
    Matrix.IsHermitian.ext ?_, Matrix.isHermitian_zero⟩
  rintro ⟨q, l⟩ ⟨p, k⟩
  rw [coefficient P K g hΩ, coefficient P K g hΩ]
  simp [eq_comm]
  split <;> simp

omit [Fintype B] [Fintype F] in
/-- **All occupations, including blocked transfers.** The squared norm of one
summand contains the incoming occupations and the outgoing enhancement and
vacancy factors. A mismatch in total momentum gives zero independently of them. -/
theorem normSq_term (hΩ : 0 < Ω) (i : Label B F) (hpq : p ≠ q) (hkl : k ≠ l) :
    ‖(interaction P K g Ω).bf (q, l) (p, k) •
      Fock.modes.collision p q k l (Fock.ket i)‖ ^ 2 =
      if P q + K l = P p + K k then
        (g / Ω) ^ 2 * MixedModes.collisionFactor i.2 i.1 p q k l else 0 := by
  rw [Fock.modes.normSq_smul_collision (Fock.hasNumbers_ket i) (Fock.isFilled_ket i) hpq hkl,
    Fock.norm_ket, coefficient P K g hΩ]
  split <;> simp [Complex.norm_real, Real.norm_eq_abs, div_pow]

/-- **Squared matrix element of the full contact interaction.** The indicated
transfer must be allowed by the occupations, so that the final label describes
the transfer of two particles. The strength includes `n_p (1 + n_q)`. -/
theorem normSq_matrix (hΩ : 0 < Ω) (i : Label B F)
    (hpq : p ≠ q) (hp : i.2 p ≠ 0) (hk : k ∈ i.1) (hl : l ∉ i.1) :
    ‖⟪Fock.ket (Fock.collisionLabel i p q k l),
      (interaction P K g Ω).hamiltonian (Fock.ket i)⟫_ℂ‖ ^ 2 =
      if P q + K l = P p + K k then
        (g / Ω) ^ 2 * (i.2 p : ℝ) * (1 + i.2 q) else 0 := by
  have hkl : k ≠ l := fun h => hl (h ▸ hk)
  rw [matrix_element _ i hpq hp hk hl, CollisionTransition.matrixElement,
    Fock.normSq_collision_matrix i hpq hkl, coefficient P K g hΩ]
  split <;> simp [MixedModes.collisionFactor, hk, hl, Complex.norm_real, Real.norm_eq_abs,
    div_pow, mul_assoc]

/-- One boson and one fermion change modes. This is the two-body matrix
element of the same Hamiltonian that acts on arbitrary populations. -/
theorem normSq_single (hΩ : 0 < Ω) (hpq : p ≠ q) (hkl : k ≠ l) :
    ‖⟪Fock.ket ({l}, Finsupp.single q 1),
      (interaction P K g Ω).hamiltonian (Fock.ket ({k}, Finsupp.single p 1))⟫_ℂ‖ ^ 2 =
      if P q + K l = P p + K k then (g / Ω) ^ 2 else 0 := by
  simpa [Fock.collisionLabel, hpq] using normSq_matrix P K g hΩ ({k}, Finsupp.single p 1)
    hpq (by simp) (k := k) (l := l) (by simp) (by simp [hkl.symm])

/-- For a momentum-conserving transfer of one particle of each species the
squared matrix element is `(g / Ω)²`. -/
theorem normSq_single_of_conserves (hΩ : 0 < Ω) (hpq : p ≠ q) (hkl : k ≠ l)
    (hm : P q + K l = P p + K k) :
    ‖⟪Fock.ket ({l}, Finsupp.single q 1),
      (interaction P K g Ω).hamiltonian (Fock.ket ({k}, Finsupp.single p 1))⟫_ℂ‖ ^ 2 =
      (g / Ω) ^ 2 := by
  rw [normSq_single P K g hΩ hpq hkl, ite_eq_left hm]

/-- In a one-dimensional box, a boson and fermion can exchange wave vectors
zero and one. At `g = 3` and `Ω = 2` the squared matrix element is `9/4`. -/
theorem exchange_example :
    let momenta : Fin 2 → Unit → ℤ := fun a _ => a.val
    let V := interaction momenta momenta 3 2
    ‖⟪Fock.ket ({0}, Finsupp.single 1 1),
      V.hamiltonian (Fock.ket ({1}, Finsupp.single 0 1))⟫_ℂ‖ ^ 2 = 9 / 4 := by
  intro momenta V
  unfold V
  rw [normSq_single_of_conserves momenta momenta 3 (by norm_num) (by decide) (by decide)
    (by funext a; simp [momenta])]
  norm_num

end Box

end

end PhyslibColdAtoms.Mixtures.Contact
