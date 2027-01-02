/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.WeakContact

/-!
# Norm of the contact interaction for a distinguishable pair

## Overview

In a box of volume Ω the contact interaction connects two pairs of modes
with matrix element g/Ω if their total momenta agree. For d modes of each
species and distinct wave vectors of the first species, each row has at most
d nonzero entries. The bound on the full one-pair sector is therefore d|g/Ω|.

For d positive, if all the pairs with matching indices have the same total
momentum, their equal superposition attains this bound. This includes every
finite set of transfers, with the incident pair counted once.
On a single incident ket the interaction produces a sum of d orthogonal
kets with equal amplitudes g/Ω. Its norm is therefore √d |g/Ω|.

## Key results

* `norm_onPair_le` bounds the operator norm on arbitrary superpositions.
* `norm_onPair_eq` proves equality when the matched pairs have common momentum.
* `interaction_matched_ket` and `norm_onPair_ket` give the action on one pair
  of matched modes and the norm of the resulting vector.
* `norm_onPair_transfers` counts the modes for a finite transfer set.
* `pairRemainder_eq` evaluates the bound on the first-order Dyson remainder.

## Hypotheses

There is one boson and one fermion in a positive volume, with a real coupling.
The estimate concerns the mixed interaction alone. The free kinetic energy
does not enter the norm.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Constants PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ}

private abbrev Pair (d : ℕ) := Fin d × Fin d

private abbrev State (d : ℕ) := ↥(sector (Fin d) (Fin d) 1 1)

private def remove (a : Pair d) : Module.End ℂ (Fock (Fin d) (Fin d)) :=
  removeTwo Fock.lower Fock.empty a

private def mixed (A : Matrix (Pair d) (Pair d) ℂ) : Coefficients (Fin d) (Fin d) :=
  ⟨0, 0, 0, A, 0⟩

private lemma mixed_form (A : Matrix (Pair d) (Pair d) ℂ) (x y : State d) :
    ⟪(mixed A).onSector 1 1 x, y⟫_ℂ =
      ∑ a, ∑ b, conj (A a b) * ⟪remove b x, remove a y⟫_ℂ := by
  change ⟪(mixed A).hamiltonian x, (y : Fock (Fin d) (Fin d))⟫_ℂ = _
  simp only [mixed, Coefficients.hamiltonian, block, Matrix.zero_apply, zero_smul,
    Finset.sum_const_zero, zero_add, add_zero, LinearMap.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, sum_inner, inner_smul_left, inner_createTwo Fock.inner_raise Fock.inner_fill,
    remove]

/-- The squared norms of the pair annihilations sum to the expectation of the
product of the two number operators, which is the identity on this sector. -/
private lemma sum_remove (x : State d) : ∑ a : Pair d, ‖remove a x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hx : (mixed 1).onSector 1 1 x = x := by
    apply Subtype.ext
    obtain ⟨hb, hf⟩ := mem_sector_iff.mp x.property
    change (Coefficients.density (Fin d) (Fin d)).hamiltonian x = _
    rw [Coefficients.density_eq, mul_apply_eq_comp, hf, map_smul, hb]
    simp
  have h := mixed_form 1 x x
  rw [hx] at h
  simp only [Matrix.one_apply, apply_ite conj, map_one, map_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h.symm

private lemma schur {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Matrix ι ι ℂ} {M : ℝ} (ha : A.IsHermitian) (hrow : ∀ a, ∑ b, ‖A a b‖ ≤ M)
    (x y : ι → E) (hx : ∑ b, ‖x b‖ ^ 2 = 1) (hy : ∑ a, ‖y a‖ ^ 2 = 1) :
    ‖∑ a, ∑ b, conj (A a b) * ⟪x b, y a⟫_ℂ‖ ≤ M := by
  have aux (z : ι → E) (hz : ∑ a, ‖z a‖ ^ 2 = 1) :
      ∑ a, ∑ b, ‖A a b‖ * ‖z a‖ ^ 2 ≤ M := by
    calc
      _ ≤ ∑ a, M * ‖z a‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow a) (sq_nonneg _)
      _ = M := by rw [← Finset.mul_sum, hz, mul_one]
  have h := aux x hx
  rw [Finset.sum_comm] at h
  have he := div_le_div_of_nonneg_right (add_le_add h (aux y hy)) (zero_le_two (α := ℝ))
  rw [add_self_div_two] at he
  refine (norm_sum_le ..).trans (le_trans ?_ he)
  simp only [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun b _ => ?_)
  have hsymm : ‖A b a‖ = ‖A a b‖ :=
    (norm_star _).symm.trans (congrArg norm (ha.apply a b))
  rw [norm_mul, Complex.norm_conj, hsymm]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans ?_
  nlinarith only [mul_nonneg (norm_nonneg (A a b)) (sq_nonneg (‖x b‖ - ‖y a‖))]

private lemma mixed_bound {A : Matrix (Pair d) (Pair d) ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : A.IsHermitian) (hrow : ∀ a, ∑ b, ‖A a b‖ ≤ M) :
    ‖(mixed A).onSector 1 1‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hM fun x y hx hy => ?_
  rw [mixed_form]
  exact (RCLike.re_le_norm _).trans (schur ha hrow (fun b => remove b x) (fun a => remove a y)
    (by rw [sum_remove, hx, one_pow]) (by rw [sum_remove, hy, one_pow]))

variable (P K : Fin d → Fin 3 → ℤ) (g : ℝ) {Ω : ℝ}

private lemma row_le (hΩ : 0 < Ω) (hP : Function.Injective P) (a : Pair d) :
    ∑ b, ‖(interaction P K g Ω).bf a b‖ ≤ d * |g / Ω| := by
  let T (b : Pair d) := P b.1 + K b.2
  let s := Finset.univ.filter fun b => T a = T b
  have hs : s.card ≤ d := by
    refine le_trans (b := (Finset.univ : Finset (Fin d)).card) ?_ (by simp)
    refine Finset.card_le_card_of_injOn Prod.snd (fun b _ => Finset.mem_univ _) ?_
    intro b hb c hc h
    have he : T b = T c :=
      (Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp hc).2
    unfold T at he
    rw [h] at he
    exact Prod.ext (hP (add_right_cancel he)) h
  have h (b : Pair d) : ‖(interaction P K g Ω).bf a b‖ = if T a = T b then |g / Ω| else 0 := by
    rw [coefficient P K g hΩ b.1 a.1 b.2 a.2]
    rw [apply_ite norm, Complex.norm_real, Real.norm_eq_abs, norm_zero]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (abs_nonneg _)

/-- **Bound on the full one-pair sector.** Fixing a total momentum and the
fermion mode leaves at most one boson mode, hence at most d entries per row. -/
theorem norm_onPair_le (hΩ : 0 < Ω) (hP : Function.Injective P) :
    ‖(interaction P K g Ω).onSector 1 1‖ ≤ d * |g / Ω| :=
  mixed_bound (by positivity) (hermitian P K g hΩ).bf (row_le P K g hΩ hP)

private def matched (i : Fin d) : State d :=
  ⟨Fock.ket ({i}, Finsupp.single i 1), ket_mem (by simp [Finsupp.single_apply]) (by simp)⟩

private lemma remove_matched (a : Pair d) (i : Fin d) :
    remove a (matched i) = if a = (i, i) then Fock.ket (∅, 0) else 0 := by
  obtain ⟨p, k⟩ := a
  by_cases hp : p = i
  · subst p
    by_cases hk : k = i
    · subst k
      simp [remove, removeTwo, matched, Fock.lower, Fock.empty, Fock.sgn, Finset.filter_singleton]
    · simp [remove, removeTwo, matched, Fock.lower, Fock.empty, hk]
  · simp [remove, removeTwo, matched, Fock.lower, hp]

private lemma form_matched (A : Matrix (Pair d) (Pair d) ℂ) (i j : Fin d) :
    ⟪(mixed A).onSector 1 1 (matched i), matched j⟫_ℂ = conj (A (j, j) (i, i)) := by
  rw [mixed_form, Finset.sum_eq_single_of_mem (j, j) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (i, i) (Finset.mem_univ _)]
    · simp [remove_matched, Fock.norm_ket]
    · intro b _ hb
      simp [remove_matched, hb]
  · intro a _ ha
    simp [remove_matched, ha]

private lemma norm_matched_sum (d : ℕ) :
    ‖∑ i : Fin d, matched i‖ ^ 2 = (d : ℝ) := by
  have hi (i j : Fin d) : ⟪matched i, matched j⟫_ℂ = if i = j then 1 else 0 := by
    change ⟪Fock.ket ({i}, Finsupp.single i 1), Fock.ket ({j}, Finsupp.single j 1)⟫_ℂ = _
    rw [Fock.inner_ket]
    by_cases h : i = j <;> simp [h]
  have h : ⟪∑ i : Fin d, matched i, ∑ j : Fin d, matched j⟫_ℂ = (d : ℂ) := by
    rw [sum_inner]
    simp [inner_sum, hi]
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact h

private lemma matched_expectation (hΩ : 0 < Ω) (hdiag : ∀ i j, P i + K i = P j + K j) :
    let x := ∑ i : Fin d, matched i
    ‖⟪(interaction P K g Ω).onSector 1 1 x, x⟫_ℂ‖ = d * |g / Ω| * d := by
  intro x
  have he (i j : Fin d) :
      ⟪(interaction P K g Ω).onSector 1 1 (matched i), matched j⟫_ℂ = ((g / Ω : ℝ) : ℂ) := by
    refine (form_matched (interaction P K g Ω).bf i j).trans ?_
    rw [coefficient P K g hΩ, ite_eq_left (hdiag j i), Complex.conj_ofReal]
  unfold x
  rw [map_sum, sum_inner]
  simp only [inner_sum, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- **Sharp norm at a common total momentum.** The d matched pairs form a
constant block. For d positive their equal superposition attains the upper bound. -/
theorem norm_onPair_eq (hΩ : 0 < Ω) (hP : Function.Injective P)
    (hdiag : ∀ i j, P i + K i = P j + K j) :
    ‖(interaction P K g Ω).onSector 1 1‖ = d * |g / Ω| := by
  refine le_antisymm (norm_onPair_le P K g hΩ hP) ?_
  by_cases hd : d = 0
  · rw [show (d : ℝ) = 0 by exact_mod_cast hd, zero_mul]
    exact norm_nonneg ((interaction P K g Ω).onSector 1 1)
  let x := ∑ i : Fin d, matched i
  let V := (interaction P K g Ω).onSector 1 1
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by positivity)
  calc
    _ = ‖⟪V x, x⟫_ℂ‖ := (matched_expectation P K g hΩ hdiag).symm
    _ ≤ ‖V x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖V‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (V.le_opNorm x) (norm_nonneg _)
    _ = ‖V‖ * d := by rw [mul_assoc, ← sq, show ‖x‖ ^ 2 = (d : ℝ) from norm_matched_sum d]

private lemma mixed_matched (A : Matrix (Pair d) (Pair d) ℂ) (a : Fin d) :
    (mixed A).hamiltonian (matched a) =
      ∑ b, A b (a, a) • createTwo Fock.raise Fock.fill b (Fock.ket (∅, 0)) := by
  simp only [mixed, Coefficients.hamiltonian, block, Matrix.zero_apply, zero_smul,
    Finset.sum_const_zero, zero_add, add_zero, LinearMap.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single_of_mem (a, a) (Finset.mem_univ _)]
  · rw [show removeTwo Fock.lower Fock.empty (a, a) (matched a) = Fock.ket (∅, 0) from
      (remove_matched (a, a) a).trans (ite_eq_left rfl)]
  · intro c _ hc
    rw [show removeTwo Fock.lower Fock.empty c (matched a) = 0 from
      (remove_matched c a).trans (ite_eq_right hc), map_zero, smul_zero]

/-- **Contact interaction on a single incident pair.** If the matched pairs
all have the same total momentum and the first species has distinct labels,
the interaction sends each of these kets to the same sum, including the
incident ket itself. -/
theorem interaction_matched_ket (hΩ : 0 < Ω) (hP : Function.Injective P)
    (hdiag : ∀ i j, P i + K i = P j + K j) (a : Fin d) :
    (interaction P K g Ω).hamiltonian (Fock.ket ({a}, Finsupp.single a 1)) =
      ((g / Ω : ℝ) : ℂ) • ∑ i : Fin d, Fock.ket ({i}, Finsupp.single i 1) := by
  refine (mixed_matched (interaction P K g Ω).bf a).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [coefficient P K g hΩ, ite_eq_left (hdiag j a)]
    simp [createTwo, Fock.raise, Fock.fill, Fock.sgn]
  · intro i _ hi
    have hm : P i + K j ≠ P a + K a :=
      fun e => hi (hP (add_right_cancel (e.trans (hdiag a j))))
    rw [coefficient P K g hΩ, ite_eq_right hm, zero_smul]

/-- **Norm on one incident ket.** For d matched pairs of common total
momentum the d orthogonal terms each contribute |g/Ω|² to the squared norm.
The result applies to either sign of the coupling. -/
theorem norm_onPair_ket (hΩ : 0 < Ω) (hP : Function.Injective P)
    (hdiag : ∀ i j, P i + K i = P j + K j) (a : Fin d) :
    let n : Label (Fin d) (Fin d) := ({a}, Finsupp.single a 1)
    ‖(interaction P K g Ω).onSector (∑ j, n.2 j) n.1.card (incoming n)‖ =
      Real.sqrt (d : ℝ) * |g / Ω| := by
  intro n
  change ‖(interaction P K g Ω).hamiltonian (Fock.ket n)‖ = _
  have hs : (↑(∑ i : Fin d, matched i) : Fock (Fin d) (Fin d)) =
      ∑ i : Fin d, Fock.ket ({i}, Finsupp.single i 1) := by
    change (sector (Fin d) (Fin d) 1 1).subtype (∑ i : Fin d, matched i) = _
    rw [map_sum]
    rfl
  have hn := congrArg Real.sqrt (norm_matched_sum d)
  rw [Real.sqrt_sq (norm_nonneg _)] at hn
  unfold n
  rw [interaction_matched_ket P K g hΩ hP hdiag, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, ← hs, mul_comm]
  exact congrArg (· * |g / Ω|) hn

/-- Operator norm on the one-pair sector for the modes specified by the
incoming labels p, i and the finite transfer set S. -/
def pairNorm (L g : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let P := fun j => p + labelAt S j
  let K := fun j => i - labelAt S j
  ‖(interaction P K g (L ^ 3)).onSector 1 1‖

/-- **Exact interaction norm for any transfer set.** Adding a transfer to
one incoming label and subtracting it from the other keeps the total fixed.
The incident pair is included whether or not S contains zero. -/
theorem norm_onPair_transfers {L : ℝ} (hL : 0 < L) (g : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) :
    pairNorm L g p i S = (insert (0 : Fin 3 → ℤ) S).card * |g / L ^ 3| := by
  refine norm_onPair_eq (fun j => p + labelAt S j) (fun j => i - labelAt S j)
    g (pow_pos hL 3) ?_ ?_
  · intro a b h
    exact (insert (0 : Fin 3 → ℤ) S).equivFin.symm.injective
      (Subtype.ext (add_left_cancel h))
  · intro a b
    abel

/-- Bound on the error in the state vector at time t, after keeping the first
Dyson correction. The norm uses the full sector with one atom of each species.
The incident modes are included even if the transfer set omits zero. -/
def pairRemainder (L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let P := fun j => p + labelAt S j
  let K := fun j => i - labelAt S j
  let V := (interaction P K g (L ^ 3)).onSector 1 1
  (t * ‖V‖ / ℏ) ^ 2 / 2

/-- **Explicit first-order remainder bound.** The norm entering the bound
depends only on the number of included modes and the matrix element g/L³. -/
theorem pairRemainder_eq {L : ℝ} (hL : 0 < L) (g t : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) :
    pairRemainder L g t p i S =
      (t * ((insert (0 : Fin 3 → ℤ) S).card * |g / L ^ 3|) / ℏ) ^ 2 / 2 := by
  rw [← norm_onPair_transfers hL g p i S]
  rfl

end

end PhyslibColdAtoms.Mixtures.Contact
