/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.CondensatePulse

/-!
# Count probabilities for two spatially separated spinor condensates

## Overview

At Alice's site N atoms occupy one spatial mode. At Bob's site M atoms
occupy another. In each mode the spin state is symmetric. The source
superposes all spins up at both sites with all spins down at both sites,
with relative amplitude ±exp(−iφ). Mixing the two signs with weights
(1 ± V)/2 models dephasing for |V| ≤ 1.

## Key results

* `cat_normalised` and `cat_symmetric` check the supplied state.
* `amplitude_eq` gives the symmetric output of the two local pulses.
* `counts_eq` sums Born weights over each pair of measured populations.
* `counts_total` includes every count, even when an entire port is empty.

The state preparation and spatial separation are assumptions. Slot labels
are summed out. No ability to address individual atoms is required.
-/

namespace PhyslibColdAtoms.CondensateBell

open PhyslibQuantumMechanics Bragg Finset Matrix Real
open scoped Kronecker

noncomputable section

/-- The sign bit selects the plus or minus superposition. -/
def cat (N M : ℕ) (σ : Bool) (φ : ℝ) (p : StringAt N × StringAt M) : ℂ :=
  (if p = (∅, ∅) then Multipartite.coeff else 0) +
  (if p = (univ, univ) then Multipartite.coeff * Circuit.sign σ * ph (-φ) else 0)

private lemma coeff_normSq : Complex.normSq Multipartite.coeff = 1 / 2 := by
  rw [Multipartite.coeff, Complex.normSq_ofReal, Bell.half_sq]

variable {N M : ℕ}

/-- A nonempty first site suffices for the two branches to be orthogonal. -/
theorem cat_normalised (hN : 0 < N) (M : ℕ) (σ : Bool) (φ : ℝ) :
    (∑ p, Complex.normSq (cat N M σ φ p)) = 1 := by
  have hn : (∅ : StringAt N) ≠ univ := by
    intro h
    have he := congrArg Finset.card h
    simp at he
    exact hN.ne he
  have h (p : StringAt N × StringAt M) :
      Complex.normSq (cat N M σ φ p) =
      (if p = (∅, ∅) then 1 / 2 else 0) + (if p = (univ, univ) then 1 / 2 else 0) := by
    by_cases hu : p = (∅, ∅)
    · simp [cat, hu, hn, coeff_normSq]
    · cases σ <;> by_cases hd : p = (univ, univ) <;>
        simp [cat, hu, hd, Circuit.sign, Complex.normSq_mul, coeff_normSq, normSq_ph,
          Ne.symm hn]
  simp_rw [h]
  norm_num [sum_add_distrib]

/-- Equal local populations of down spins give equal amplitudes. -/
theorem cat_symmetric (σ : Bool) (φ : ℝ) {s s' : StringAt N} {t t' : StringAt M}
    (hs : s.card = s'.card) (ht : t.card = t'.card) :
    cat N M σ φ (s, t) = cat N M σ φ (s', t') := by
  simp only [cat, Prod.mk.injEq, ← card_eq_zero, ← card_eq_iff_eq_univ, hs, ht]

/-- Two local collective rotations acting on the supplied state. -/
def amplitude (σ : Bool) (φ α β : ℝ) (s : StringAt N) (t : StringAt M) : ℂ :=
  ((pulse N α ⊗ₖ pulse M β) *ᵥ cat N M σ φ) (s, t)

/-- The output is again symmetric at each site. All strings with the same
pair of counts share a complex amplitude. -/
theorem amplitude_eq (σ : Bool) (φ α β : ℝ) (s : StringAt N) (t : StringAt M) :
    amplitude σ φ α β s t =
      Multipartite.coeff * Multipartite.coeff ^ N * Multipartite.coeff ^ M *
        (1 + ((Circuit.sign σ * Circuit.sign (parity s.card) *
          Circuit.sign (parity t.card) : ℝ) : ℂ) * ph (-(N * α + M * β + φ))) := by
  have hp : ph (-(N * α + M * β + φ)) = ph (-(N * α)) * ph (-(M * β)) * ph (-φ) := by
    rw [← ph_add, ← ph_add]
    congr 1
    ring
  simp only [amplitude, mulVec, dotProduct, cat, mul_add, sum_add_distrib,
    mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, kroneckerMap_apply,
    pulse_up, pulse_down, Complex.ofReal_mul, hp]
  ring

private theorem interference (σ a b : Bool) (θ : ℝ) :
    Complex.normSq (1 + ((Circuit.sign σ * Circuit.sign a * Circuit.sign b : ℝ) : ℂ) *
      ph (-θ)) = 2 + 2 * Circuit.sign σ * Circuit.sign a * Circuit.sign b * cos θ := by
  cases σ <;> cases a <;> cases b <;>
    simp [Circuit.sign, ← sub_eq_add_neg, Bell.normSq_one_add_ph, Bell.normSq_one_sub_ph]

/-- Born probability of a single output spin string at each site. -/
theorem born_eq (σ : Bool) (φ α β : ℝ) (s : StringAt N) (t : StringAt M) :
    Complex.normSq (amplitude σ φ α β s t) = (1 / 2) ^ N * (1 / 2) ^ M *
      (1 + Circuit.sign σ * Circuit.sign (parity s.card) * Circuit.sign (parity t.card) *
        cos (N * α + M * β + φ)) := by
  rw [amplitude_eq, Complex.normSq_mul, interference, Complex.normSq_mul,
    Complex.normSq_mul, map_pow, map_pow, coeff_normSq]
  ring

/-- A mixture of two opposite cat phases with signed contrast V. -/
def prob (V φ α β : ℝ) (s : StringAt N) (t : StringAt M) : ℝ :=
  (1 + V) / 2 * Complex.normSq (amplitude false φ α β s t) +
  (1 - V) / 2 * Complex.normSq (amplitude true φ α β s t)

theorem prob_eq (V φ α β : ℝ) (s : StringAt N) (t : StringAt M) :
    prob V φ α β s t = (1 / 2) ^ N * (1 / 2) ^ M *
      (1 + Circuit.sign (parity s.card) * Circuit.sign (parity t.card) *
        (V * cos (N * α + M * β + φ))) := by
  simp only [prob, born_eq, Circuit.sign, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Joint count law. A detector distinguishes occupations, summing
over the orthogonal strings in the corresponding two output sectors. -/
def counts (N M : ℕ) (V φ α β : ℝ) (k l : ℕ) : ℝ :=
  ∑ s ∈ powersetCard k (univ : StringAt N), ∑ t ∈ powersetCard l (univ : StringAt M),
    prob V φ α β s t

theorem counts_nonneg (N M : ℕ) {V : ℝ} (hV : |V| ≤ 1) (φ α β : ℝ) (k l : ℕ) :
    0 ≤ counts N M V φ α β k l := by
  obtain ⟨hl, hu⟩ := abs_le.mp hV
  apply sum_nonneg
  intro s _
  apply sum_nonneg
  intro t _
  exact add_nonneg (mul_nonneg (by linarith) (Complex.normSq_nonneg _))
    (mul_nonneg (by linarith) (Complex.normSq_nonneg _))

theorem counts_eq (N M : ℕ) (V φ α β : ℝ) (k l : ℕ) :
    counts N M V φ α β k l = weight N k * weight M l *
      (1 + Circuit.sign (parity k) * Circuit.sign (parity l) *
        (V * cos (N * α + M * β + φ))) := by
  let c := (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ M *
    (1 + Circuit.sign (parity k) * Circuit.sign (parity l) * (V * cos (N * α + M * β + φ)))
  calc
    _ = ∑ _s ∈ powersetCard k (univ : StringAt N),
          ∑ _t ∈ powersetCard l (univ : StringAt M), c := by
      refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
      rw [prob_eq, (mem_powersetCard.mp hs).2, (mem_powersetCard.mp ht).2]
    _ = _ := by
      simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
        c, weight, div_pow, one_pow]
      ring

private lemma sum_fringe {L : ℕ} (hL : 0 < L) (a c : ℝ) :
    (∑ k ∈ range (L + 1), (a * weight L k + c * (Circuit.sign (parity k) * weight L k))) = a := by
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_weight, sum_sign_weight hL]
  ring

/-- Alice's count marginal is independent of both rotations and the source phase. -/
theorem counts_left (N : ℕ) (hM : 0 < M) (V φ α β : ℝ) (k : ℕ) :
    (∑ l ∈ range (M + 1), counts N M V φ α β k l) = weight N k := by
  refine Eq.trans (sum_congr rfl fun l _ => ?_)
    (sum_fringe hM _ (weight N k * Circuit.sign (parity k) * (V * cos (N * α + M * β + φ))))
  rw [counts_eq]
  ring

/-- Bob's marginal is likewise binomial for every nonempty first site. -/
theorem counts_right (hN : 0 < N) (M : ℕ) (V φ α β : ℝ) (l : ℕ) :
    (∑ k ∈ range (N + 1), counts N M V φ α β k l) = weight M l := by
  refine Eq.trans (sum_congr rfl fun k _ => ?_)
    (sum_fringe hN _ (weight M l * Circuit.sign (parity l) * (V * cos (N * α + M * β + φ))))
  rw [counts_eq]
  ring

theorem counts_total (N : ℕ) (hM : 0 < M) (V φ α β : ℝ) :
    (∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1), counts N M V φ α β k l) = 1 := by
  simp_rw [counts_left N hM, sum_weight]

/-- Count law for just one polarised input. -/
def pole (N : ℕ) (α : ℝ) (down : Bool) (k : ℕ) : ℝ :=
  ∑ s ∈ powersetCard k (univ : StringAt N),
    Complex.normSq (pulse N α s (if down then univ else ∅))

theorem pole_eq (N : ℕ) (α : ℝ) (down : Bool) (k : ℕ) : pole N α down k = weight N k := by
  have hs (s : StringAt N) : Complex.normSq (Circuit.sign (parity s.card) : ℂ) = 1 := by
    cases parity s.card <;> simp [Circuit.sign]
  cases down <;>
    simp [pole, pulse_up, pulse_down, Complex.normSq_mul, normSq_ph, hs, coeff_normSq,
      weight, nsmul_eq_mul, div_eq_mul_inv]

/-- An incoherent classical choice between the two product inputs gives
the zero-contrast count law for any mixing probability p. -/
theorem incoherent (N M : ℕ) (p φ α β : ℝ) (k l : ℕ) :
    p * (pole N α false k * pole M β false l) +
    (1 - p) * (pole N α true k * pole M β true l) = counts N M 0 φ α β k l := by
  simp only [pole_eq, counts_eq]
  ring

end
end PhyslibColdAtoms.CondensateBell
