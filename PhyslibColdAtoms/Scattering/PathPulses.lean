/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CrossedPairs

/-!
# An atom whose two paths see different laser strengths

## Overview

An atom comes to the mirror pulse on two paths, and long after the collision these are far apart. So a laser beam with a profile has another
strength on each of them. The mirror pulse moves the two parts of the atom with two different areas. What it misses flies on, and is far
from the rest when the splitting pulse comes. There are then three places where the atom can be: the place where the two paths meet, and
one for the missed part of each path. The splitting pulse has its own strength at each of them, and parts at different places don't interfere.
So three `2 × 2` matrices describe what the lasers do to one momentum of the atom, one matrix for each place.

## Key results

* `Branches`, `Branches.Complete` : the three matrices, and the condition that no atom gets lost.
* `branchProb`, `sum_branchProb`, `corr_branchProb` : the four outcomes of a pair.
* `Branches.Complete.contraction` : the bias and the turn of the measurement together.
* `branches_point_ge`, `chsh_branch_ge` : what such pulses cost one pair, first without crossed pairs and then with them.
* `pathPulses`, `pathPulses_facts` : a mirror pulse with two strengths and a splitting pulse with three. **The missed parts only cost the
  square of their amplitude**, and two unequal mirror strengths the square of their difference.

## Hypotheses

A pulse moves an atom between two momenta. What the mirror pulse misses is far from the rest when the splitting pulse comes, so it doesn't interfere.
`AtomPlaces` derives this from the equation of motion, as a limit for a long flight.
-/

namespace PhyslibColdAtoms.Scattering

open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped ComplexConjugate

/-! ## A. Three places -/

/-- What the lasers do to one momentum of an atom: one matrix for each of the three places where the atom can be at the end. -/
abbrev Branches := Fin 3 → Matrix (Fin 2) (Fin 2) ℂ

namespace Branches

variable (U V : Branches)

/-- **No atom gets lost**, all places together. -/
structure Complete : Prop where
  first : ∑ k, (Complex.normSq (U k 0 0) + Complex.normSq (U k 1 0)) = 1
  second : ∑ k, (Complex.normSq (U k 0 1) + Complex.normSq (U k 1 1)) = 1
  cross : ∑ k, (conj (U k 0 0) * U k 0 1 + conj (U k 1 0) * U k 1 1) = 0

/-- How much more often than not an atom from the first momentum comes out in it. -/
noncomputable def bias₀ : ℝ := ∑ k, (Complex.normSq (U k 0 0) - Complex.normSq (U k 1 0))

/-- The same for the second momentum. -/
noncomputable def bias₁ : ℝ := ∑ k, (Complex.normSq (U k 1 1) - Complex.normSq (U k 0 1))

/-- How the coherence of the two momenta becomes a difference of the outcomes. -/
noncomputable def turn : ℂ := ∑ k, pulseTurn (U k)

/-- An atom that is always at one place, with one matrix for all of it. -/
def single (A : Matrix (Fin 2) (Fin 2) ℂ) : Branches := ![A, 0, 0]

lemma single_complete {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) : (single A).Complete := by
  obtain ⟨a1, a2, -, a4⟩ := column_facts hA
  constructor <;> simp [single, Fin.sum_univ_three, a1, a2, a4]

variable {U V}

/-- **The bias and the turn together** are at most one, as for a single matrix. -/
lemma Complete.contraction (h : U.Complete) : U.bias₀ ^ 2 + ‖U.turn‖ ^ 2 ≤ 1 ∧ U.bias₁ ^ 2 + ‖U.turn‖ ^ 2 ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have r3 := congrArg Complex.re h3
  have i3 := congrArg Complex.im h3
  have t := Complex.sq_norm U.turn
  rw [Complex.normSq_apply] at t
  obtain ⟨x, hx⟩ : ∃ x, x = U.turn.re := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = U.turn.im := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = U.bias₀ := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b, b = U.bias₁ := ⟨_, rfl⟩
  rw [t, ← hx, ← hy, ← hb, ← hb']
  -- the part of the measured first column that the two columns don't hold, and the same for the second
  have k0 : 0 ≤ ∑ k, (Complex.normSq (U k 0 0 - b * U k 0 0 - (x - y * Complex.I) * U k 0 1) +
      Complex.normSq (-U k 1 0 - b * U k 1 0 - (x - y * Complex.I) * U k 1 1)) :=
    Finset.sum_nonneg fun k _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have k1 : 0 ≤ ∑ k, (Complex.normSq (U k 0 1 + b' * U k 0 1 - (x + y * Complex.I) * U k 0 0) +
      Complex.normSq (-U k 1 1 + b' * U k 1 1 - (x + y * Complex.I) * U k 1 0)) :=
    Finset.sum_nonneg fun k _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  simp only [bias₀, bias₁, turn, pulseTurn, Fin.sum_univ_three, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at *
  constructor
  · refine le_of_sub_nonneg (k0.trans (le_of_eq ?_))
    linear_combination (1 + b ^ 2) * h1 + (x ^ 2 + y ^ 2) * h2 + 2 * b * hb + 2 * x * hx + 2 * y * hy + 2 * b * x * r3 + 2 * b * y * i3
  · refine le_of_sub_nonneg (k1.trans (le_of_eq ?_))
    linear_combination (1 + b' ^ 2) * h2 + (x ^ 2 + y ^ 2) * h1 + 2 * b' * hb' + 2 * x * hx + 2 * y * hy - 2 * b' * x * r3 - 2 * b' * y * i3

lemma Complete.abs_bias₀_le (h : U.Complete) : |U.bias₀| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith [h.contraction.1, sq_nonneg ‖U.turn‖])
lemma Complete.abs_bias₁_le (h : U.Complete) : |U.bias₁| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith [h.contraction.2, sq_nonneg ‖U.turn‖])
lemma Complete.norm_turn_le (h : U.Complete) : ‖U.turn‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [h.contraction.1, sq_nonneg U.bias₀])

/-- Each entry of each matrix is at most one. -/
lemma Complete.norm_entry_le (h : U.Complete) (k : Fin 3) (i j : Fin 2) : ‖U k i j‖ ≤ 1 := by
  obtain ⟨h1, h2, -⟩ := h
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  rw [← Complex.normSq_eq_norm_sq]
  have n : ∀ k i j, 0 ≤ Complex.normSq (U k i j) := fun _ _ _ => Complex.normSq_nonneg _
  have a := Finset.single_le_sum (f := fun k => Complex.normSq (U k 0 0) + Complex.normSq (U k 1 0)) (fun k _ => add_nonneg (n _ _ _) (n _ _ _)) (Finset.mem_univ k)
  have b := Finset.single_le_sum (f := fun k => Complex.normSq (U k 0 1) + Complex.normSq (U k 1 1)) (fun k _ => add_nonneg (n _ _ _) (n _ _ _)) (Finset.mem_univ k)
  have n1 := n k 0 0
  have n2 := n k 1 0
  have n3 := n k 0 1
  have n4 := n k 1 1
  rw [h1] at a
  rw [h2] at b
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

end Branches

/-! ## B. The outcomes of a pair -/

/-- **The probability of one outcome of a pair**: the sum over the places where the two atoms can be. -/
noncomputable def branchProb (U V : Branches) (ψ : PairState) (i j : Fin 2) : ℝ := ∑ k, ∑ l, outProb (U k) (V l) ψ i j

lemma branchProb_nonneg (U V : Branches) (ψ : PairState) (i j : Fin 2) : 0 ≤ branchProb U V ψ i j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- For one place it is `outProb`. -/
lemma branchProb_single (A A' : Matrix (Fin 2) (Fin 2) ℂ) (u v v' w : ℂ) : branchProb (.single A) (.single A') (fourPair u v v' w) = outProb A A' (fourPair u v v' w) := by
  funext i j
  simp [branchProb, Branches.single, Fin.sum_univ_three, outProb_fourPair]

section Pair

variable {U V : Branches}

/-- The correlation for two matrices of any kind. -/
lemma corr_any (A A' : Matrix (Fin 2) (Fin 2) ℂ) (u v v' w : ℂ) : corr (outProb A A' (fourPair u v v' w)) =
    (Complex.normSq (A 0 0) - Complex.normSq (A 1 0)) * (Complex.normSq (A' 0 0) - Complex.normSq (A' 1 0)) * ‖u‖ ^ 2 +
      (Complex.normSq (A 1 1) - Complex.normSq (A 0 1)) * (Complex.normSq (A' 1 1) - Complex.normSq (A' 0 1)) * ‖w‖ ^ 2 +
        2 * (pulseTurn A * pulseTurn A' * (conj u * w)).re -
      ((Complex.normSq (A 0 0) - Complex.normSq (A 1 0)) * (Complex.normSq (A' 1 1) - Complex.normSq (A' 0 1)) * ‖v‖ ^ 2 +
        (Complex.normSq (A 1 1) - Complex.normSq (A 0 1)) * (Complex.normSq (A' 0 0) - Complex.normSq (A' 1 0)) * ‖v'‖ ^ 2 -
          2 * (pulseTurn A * conj (pulseTurn A') * (conj v * v')).re) +
      2 * ((Complex.normSq (A 0 0) - Complex.normSq (A 1 0)) * (pulseTurn A' * (conj u * v)).re - (Complex.normSq (A 1 1) - Complex.normSq (A 0 1)) *
          (pulseTurn A' * (conj v' * w)).re + (Complex.normSq (A' 0 0) - Complex.normSq (A' 1 0)) * (pulseTurn A * (conj u * v')).re -
        (Complex.normSq (A' 1 1) - Complex.normSq (A' 0 1)) * (pulseTurn A * (conj v * w)).re) := by
  rw [← Complex.ofReal_inj]
  have e : ∀ z : ℂ, (z.re : ℂ) = (z + conj z) / 2 := fun z => by rw [Complex.add_conj]; push_cast; ring
  simp only [corr, outProb_fourPair, ← Complex.normSq_eq_norm_sq, pulseTurn]
  push_cast
  simp only [e, ← Complex.mul_conj, map_add, map_sub, map_mul, Complex.conj_conj]
  ring

/-- The sum of the four outcomes for two matrices of any kind. -/
lemma sum_any (A A' : Matrix (Fin 2) (Fin 2) ℂ) (u v v' w : ℂ) : outProb A A' (fourPair u v v' w) 0 0 + outProb A A' (fourPair u v v' w) 0 1 +
      outProb A A' (fourPair u v v' w) 1 0 + outProb A A' (fourPair u v v' w) 1 1 =
    (Complex.normSq (A 0 0) + Complex.normSq (A 1 0)) * (Complex.normSq (A' 0 0) + Complex.normSq (A' 1 0)) * ‖u‖ ^ 2 +
      (Complex.normSq (A 0 1) + Complex.normSq (A 1 1)) * (Complex.normSq (A' 0 1) + Complex.normSq (A' 1 1)) * ‖w‖ ^ 2 +
      (Complex.normSq (A 0 0) + Complex.normSq (A 1 0)) * (Complex.normSq (A' 0 1) + Complex.normSq (A' 1 1)) * ‖v‖ ^ 2 +
      (Complex.normSq (A 0 1) + Complex.normSq (A 1 1)) * (Complex.normSq (A' 0 0) + Complex.normSq (A' 1 0)) * ‖v'‖ ^ 2 +
      2 * ((conj (A 0 0) * A 0 1 + conj (A 1 0) * A 1 1) * (conj (A' 0 0) * A' 0 1 + conj (A' 1 0) * A' 1 1) * (conj u * w)).re +
      2 * ((conj (A 0 0) * A 0 1 + conj (A 1 0) * A 1 1) * conj (conj (A' 0 0) * A' 0 1 + conj (A' 1 0) * A' 1 1) * (conj v * v')).re +
      2 * ((Complex.normSq (A 0 0) + Complex.normSq (A 1 0)) * ((conj (A' 0 0) * A' 0 1 + conj (A' 1 0) * A' 1 1) * (conj u * v)).re +
        (Complex.normSq (A 0 1) + Complex.normSq (A 1 1)) * ((conj (A' 0 0) * A' 0 1 + conj (A' 1 0) * A' 1 1) * (conj v' * w)).re +
        (Complex.normSq (A' 0 0) + Complex.normSq (A' 1 0)) * ((conj (A 0 0) * A 0 1 + conj (A 1 0) * A 1 1) * (conj u * v')).re +
        (Complex.normSq (A' 0 1) + Complex.normSq (A' 1 1)) * ((conj (A 0 0) * A 0 1 + conj (A 1 0) * A 1 1) * (conj v * w)).re) := by
  rw [← Complex.ofReal_inj]
  have e : ∀ z : ℂ, (z.re : ℂ) = (z + conj z) / 2 := fun z => by rw [Complex.add_conj]; push_cast; ring
  simp only [outProb_fourPair, ← Complex.normSq_eq_norm_sq]
  push_cast
  simp only [e, ← Complex.mul_conj, map_add, map_mul, Complex.conj_conj]
  ring

/-- Sums over the places of both atoms of products of one factor for each atom. -/
lemma sum_places {R : Type*} [CommRing R] (f g : Fin 3 → R) (c : R) : ∑ k, ∑ l, f k * g l * c = (∑ k, f k) * (∑ l, g l) * c := by
  simp only [Fin.sum_univ_three]; ring

/-- **The four outcomes add up to the weight.** -/
theorem sum_branchProb (hU : U.Complete) (hV : V.Complete) (u v v' w : ℂ) : branchProb U V (fourPair u v v' w) 0 0 +
    branchProb U V (fourPair u v v' w) 0 1 + branchProb U V (fourPair u v v' w) 1 0 + branchProb U V (fourPair u v v' w) 1 1 =
      (‖u‖ ^ 2 + ‖w‖ ^ 2) + (‖v‖ ^ 2 + ‖v'‖ ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hU
  obtain ⟨g1, g2, g3⟩ := hV
  simp only [branchProb, ← Finset.sum_add_distrib, sum_any]
  obtain ⟨n₀, hn₀⟩ : ∃ n : Fin 3 → ℝ, n = fun k => Complex.normSq (U k 0 0) + Complex.normSq (U k 1 0) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n : Fin 3 → ℝ, n = fun k => Complex.normSq (U k 0 1) + Complex.normSq (U k 1 1) := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ n : Fin 3 → ℝ, n = fun k => Complex.normSq (V k 0 0) + Complex.normSq (V k 1 0) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ n : Fin 3 → ℝ, n = fun k => Complex.normSq (V k 0 1) + Complex.normSq (V k 1 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ n : Fin 3 → ℂ, n = fun k => conj (U k 0 0) * U k 0 1 + conj (U k 1 0) * U k 1 1 := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ n : Fin 3 → ℂ, n = fun k => conj (V k 0 0) * V k 0 1 + conj (V k 1 0) * V k 1 1 := ⟨_, rfl⟩
  have a1 : ∑ k, n₀ k = 1 := by rw [hn₀]; exact h1
  have a2 : ∑ k, n₁ k = 1 := by rw [hn₁]; exact h2
  have a3 : ∑ k, g k = 0 := by rw [hg]; exact h3
  have b1 : ∑ k, m₀ k = 1 := by rw [hm₀]; exact g1
  have b2 : ∑ k, m₁ k = 1 := by rw [hm₁]; exact g2
  have b3 : ∑ k, g' k = 0 := by rw [hg']; exact g3
  have r : ∀ (f : Fin 3 → ℂ), ∑ k, f k = 0 → ∀ c : ℂ, ∑ k, (f k * c).re = 0 := fun f hf c => by
    rw [← Complex.re_sum, ← Finset.sum_mul, hf, zero_mul, Complex.zero_re]
  have q : ∀ (f f' : Fin 3 → ℂ), ∑ k, f k = 0 → ∀ c : ℂ, ∑ k, ∑ l, (f k * f' l * c).re = 0 := fun f f' hf c => by
    simp only [← Complex.re_sum]
    rw [sum_places, hf, zero_mul, zero_mul, Complex.zero_re]
  have s : ∀ (f : Fin 3 → ℝ) (f' : Fin 3 → ℂ), ∑ k, f' k = 0 → ∀ c : ℂ, ∑ k, ∑ l, f k * (f' l * c).re = 0 := fun f f' hf c => by
    simp only [← Finset.mul_sum, r f' hf c, mul_zero, Finset.sum_const_zero]
  have s' : ∀ (f : Fin 3 → ℝ) (f' : Fin 3 → ℂ), ∑ k, f' k = 0 → ∀ c : ℂ, ∑ k, ∑ l, f l * (f' k * c).re = 0 := fun f f' hf c => by
    rw [Finset.sum_comm]; exact s f f' hf c
  have e : ∀ k l, (Complex.normSq (U k 0 0) + Complex.normSq (U k 1 0)) = n₀ k ∧ (Complex.normSq (U k 0 1) + Complex.normSq (U k 1 1)) = n₁ k ∧
      (Complex.normSq (V l 0 0) + Complex.normSq (V l 1 0)) = m₀ l ∧ (Complex.normSq (V l 0 1) + Complex.normSq (V l 1 1)) = m₁ l ∧
        conj (U k 0 0) * U k 0 1 + conj (U k 1 0) * U k 1 1 = g k ∧ conj (V l 0 0) * V l 0 1 + conj (V l 1 0) * V l 1 1 = g' l := fun k l => by
    rw [hn₀, hn₁, hm₀, hm₁, hg, hg']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [fun k => (e k 0).1, fun k => (e k 0).2.1, fun l => (e 0 l).2.2.1, fun l => (e 0 l).2.2.2.1, fun k => (e k 0).2.2.2.2.1,
    fun l => (e 0 l).2.2.2.2.2, Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ)), q g _ a3, s _ _ b3, s' _ _ a3, sum_places, a1, a2, b1, b2]
  ring

/-- **The correlation of a pair**: the first line is the one without crossed pairs. -/
theorem corr_branchProb (U V : Branches) (u v v' w : ℂ) : corr (branchProb U V (fourPair u v v' w)) =
    U.bias₀ * V.bias₀ * ‖u‖ ^ 2 + U.bias₁ * V.bias₁ * ‖w‖ ^ 2 + 2 * (U.turn * V.turn * (conj u * w)).re -
      (U.bias₀ * V.bias₁ * ‖v‖ ^ 2 + U.bias₁ * V.bias₀ * ‖v'‖ ^ 2 - 2 * (U.turn * conj V.turn * (conj v * v')).re) +
      2 * (U.bias₀ * (V.turn * (conj u * v)).re - U.bias₁ * (V.turn * (conj v' * w)).re + V.bias₀ * (U.turn * (conj u * v')).re -
        V.bias₁ * (U.turn * (conj v * w)).re) := by
  have h : corr (branchProb U V (fourPair u v v' w)) = ∑ k, ∑ l, corr (outProb (U k) (V l) (fourPair u v v' w)) := by
    simp only [corr, branchProb, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h]
  simp only [corr_any]
  simp only [Branches.bias₀, Branches.bias₁, Branches.turn]
  simp only [Fin.sum_univ_three, map_add, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring

end Pair

/-! ## C. The price for one pair -/

section Price

variable {UA UB : ℝ → Branches}

/-- **The Bell pairs.** The measurements of the two atoms turn the coherence nearly as two splitting pulses `S`, `S'` behind mirrors with the phases
`eA`, `eB`, up to `dA` and `dB`, and have biases of at most `βA`, `βB`. -/
theorem branches_point_ge {S S' : PulseShape} (hS : S.duration = S'.duration) {ΔA ΔB dA dB βA βB κ q : ℝ} (hκ : 0 < κ) {eA eB : ℂ} (nA : ‖eA‖ = 1)
    (nB : ‖eB‖ = 1) (tA : ∀ φ, ‖(UA φ).turn - Complex.I * ph φ * conj (S.turn ΔA) * eA‖ ≤ dA)
    (tB : ∀ φ, ‖(UB φ).turn - Complex.I * ph φ * conj (S'.turn ΔB) * eB‖ ≤ dB) (hB : ∀ φ, (UB φ).Complete)
    (bA : ∀ φ, |(UA φ).bias₀| ≤ βA ∧ |(UA φ).bias₁| ≤ βA) (bB : ∀ φ, |(UB φ).bias₀| ≤ βB ∧ |(UB φ).bias₁| ≤ βB)
    (hq : 2 * Real.sqrt 2 * (dA + dB) + (βA ^ 2 + βB ^ 2) + 2 * Real.sqrt 2 * (((S.bias ΔA ^ 2 + S'.bias ΔB ^ 2) / 2 +
      (|ΔA + ΔB| * S.duration + S.mismatch S') ^ 2 / 2) + (|ΔA + ΔB| * S.duration + S.mismatch S') ^ 2 / (2 * κ)) ≤ q) (u w : ℂ) (α : ℝ) :
    2 * Real.sqrt 2 * ((1 + κ) * (2 * (ph α * (eA * eB * (conj u * w))).re) - κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) - q * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
      bellS (fun φA φB => (UA φA).bias₀ * (UB φB).bias₀ * ‖u‖ ^ 2 + (UA φA).bias₁ * (UB φB).bias₁ * ‖w‖ ^ 2 +
          2 * ((UA φA).turn * (UB φB).turn * (conj u * w)).re) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨N, hN⟩ : ∃ N, N = ‖u‖ ^ 2 + ‖w‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = conj u * w := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hcN : 2 * ‖c‖ ≤ N := by
    rw [hc, hN, norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  obtain ⟨f₀, hf₀⟩ : ∃ x, x = 3 * Real.pi / 4 := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ x, x = 5 * Real.pi / 4 := ⟨_, rfl⟩
  obtain ⟨α₁, hα₁⟩ : ∃ x, x = α + Real.pi / 2 := ⟨_, rfl⟩
  have k2 := mul_le_mul_of_nonneg_right (neg_le_chsh_bias (bA α).1 (bA α₁).1 (bB f₀).1 (bB f₁).1) (sq_nonneg ‖u‖)
  have k3 := mul_le_mul_of_nonneg_right (neg_le_chsh_bias (bA α).2 (bA α₁).2 (bB f₀).2 (bB f₁).2) (sq_nonneg ‖w‖)
  have k1 := mirrors_ge hα₁ hf₀ hf₁ (tA α) (tA α₁) (tB f₀) (tB f₁) (hB f₀).norm_turn_le (hB f₁).norm_turn_le (S.norm_turn_le ΔA) nA hcN
  have ng : 2 * ‖ph α * (eA * eB * c)‖ ≤ N := by rw [norm_mul, norm_mul, norm_mul, norm_ph, nA, nB]; linarith
  have k8 := mul_le_mul_of_nonneg_left (splitters_ge hS hκ ΔA ΔB ng) (by positivity : 0 ≤ 2 * Real.sqrt 2)
  have k9 := mul_le_mul_of_nonneg_right hq hN0
  obtain ⟨g, hg⟩ : ∃ g, g = |ΔA + ΔB| * S.duration + S.mismatch S' := ⟨_, rfl⟩
  rw [← hg] at k8 k9
  rw [← hf₀, ← hf₁, ← hα₁]
  simp only [bellS, ← hN, ← hc]
  have e : (βA ^ 2 + βB ^ 2) * N = (βA ^ 2 + βB ^ 2) * ‖u‖ ^ 2 + (βA ^ 2 + βB ^ 2) * ‖w‖ ^ 2 := by rw [hN]; ring
  clear tA tB bA bB hq
  linarith

/-- What the crossed pairs change in the correlation, as in `abs_corr_four_sub_le`. -/
theorem abs_corr_branch_sub_le {U V : Branches} (hU : U.Complete) (hV : V.Complete) {β β' : ℝ} (b₀ : |U.bias₀| ≤ β) (b₁ : |U.bias₁| ≤ β) (b₀' : |V.bias₀| ≤ β')
    (b₁' : |V.bias₁| ≤ β') (u v v' w : ℂ) : |corr (branchProb U V (fourPair u v v' w)) -
      (U.bias₀ * V.bias₀ * ‖u‖ ^ 2 + U.bias₁ * V.bias₁ * ‖w‖ ^ 2 + 2 * (U.turn * V.turn * (conj u * w)).re)| ≤ (‖v‖ ^ 2 + ‖v'‖ ^ 2) +
      2 * ((β + β') * (Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) * Real.sqrt (‖v‖ ^ 2 + ‖v'‖ ^ 2))) := by
  obtain ⟨X, hX⟩ : ∃ X, X = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) * Real.sqrt (‖v‖ ^ 2 + ‖v'‖ ^ 2) := ⟨_, rfl⟩
  have tU := hU.norm_turn_le
  have tV := hV.norm_turn_le
  obtain ⟨cU₀, cU₁⟩ := hU.contraction
  obtain ⟨cV₀, cV₁⟩ := hV.contraction
  have two : ∀ {x y s t : ℝ}, x ^ 2 + s ^ 2 ≤ 1 → y ^ 2 + t ^ 2 ≤ 1 → |x * y| + s * t ≤ 1 := fun {x y s t} h1 h2 => by
    rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_nonneg (s - t), sq_abs x, sq_abs y]
  have c1 : |U.bias₀ * V.bias₁ * ‖v‖ ^ 2 + U.bias₁ * V.bias₀ * ‖v'‖ ^ 2 - 2 * (U.turn * conj V.turn * (conj v * v')).re| ≤ ‖v‖ ^ 2 + ‖v'‖ ^ 2 := by
    have h1 : |(U.turn * conj V.turn * (conj v * v')).re| ≤ ‖U.turn‖ * ‖V.turn‖ * (‖v‖ * ‖v'‖) := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    have h2 := mul_le_mul_of_nonneg_right (two cU₀ cV₁) (sq_nonneg ‖v‖)
    have h3 := mul_le_mul_of_nonneg_right (two cU₁ cV₀) (sq_nonneg ‖v'‖)
    have h4 := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖v‖ ‖v'‖) (by positivity : 0 ≤ ‖U.turn‖ * ‖V.turn‖)
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul _ (‖v‖ ^ 2), abs_mul _ (‖v'‖ ^ 2), abs_of_nonneg (sq_nonneg ‖v‖), abs_of_nonneg (sq_nonneg ‖v'‖), abs_mul (2 : ℝ), abs_two]
    linarith
  have one : ∀ {t : ℂ} {b β : ℝ} (x y : ℂ), ‖t‖ ≤ 1 → |b| ≤ β → |b * (t * (conj x * y)).re| ≤ β * (‖x‖ * ‖y‖) := fun {t b β} x y ht hb => by
    rw [abs_mul]
    refine mul_le_mul hb ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _) ((abs_nonneg _).trans hb)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_left (by positivity) ht
  have β0 : 0 ≤ β := (abs_nonneg _).trans b₀
  have β0' : 0 ≤ β' := (abs_nonneg _).trans b₀'
  have o1 := abs_le.1 (one u v tV b₀)
  have o2 := abs_le.1 (one v' w tV b₁)
  have o3 := abs_le.1 (one u v' tU b₀')
  have o4 := abs_le.1 (one v w tU b₁')
  have x1 : ‖u‖ * ‖v‖ + ‖w‖ * ‖v'‖ ≤ X := by rw [hX]; exact cauchy_two _ _ _ _
  have x2 : ‖u‖ * ‖v'‖ + ‖w‖ * ‖v‖ ≤ X := by rw [hX, add_comm (‖v‖ ^ 2)]; exact cauchy_two _ _ _ _
  have y1 := mul_le_mul_of_nonneg_left x1 β0
  have y2 := mul_le_mul_of_nonneg_left x2 β0'
  have c := abs_le.1 c1
  rw [corr_branchProb, ← hX, abs_le]
  constructor <;> linarith

/-- The CHSH sum with crossed pairs, as in `chsh_four_ge`. -/
theorem chsh_branch_ge (hA : ∀ φ, (UA φ).Complete) (hB : ∀ φ, (UB φ).Complete) {βA βB τ : ℝ} (hτ : 0 < τ)
    (bA : ∀ φ, |(UA φ).bias₀| ≤ βA ∧ |(UA φ).bias₁| ≤ βA) (bB : ∀ φ, |(UB φ).bias₀| ≤ βB ∧ |(UB φ).bias₁| ≤ βB) (u v v' w : ℂ) (a₀ a₁ b₀ b₁ : ℝ) :
    bellS (fun φ₁ φ₂ => (UA φ₁).bias₀ * (UB φ₂).bias₀ * ‖u‖ ^ 2 + (UA φ₁).bias₁ * (UB φ₂).bias₁ * ‖w‖ ^ 2 +
          2 * ((UA φ₁).turn * (UB φ₂).turn * (conj u * w)).re) a₀ a₁ b₀ b₁ - τ * (βA + βB) ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) - (4 + 16 / τ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤
      bellS (fun φ₁ φ₂ => corr (branchProb (UA φ₁) (UB φ₂) (fourPair u v v' w))) a₀ a₁ b₀ b₁ := by
  have k := fun φ₁ φ₂ => abs_corr_branch_sub_le (hA φ₁) (hB φ₂) (bA φ₁).1 (bA φ₁).2 (bB φ₂).1 (bB φ₂).2 u v v' w
  obtain ⟨x, hx⟩ : ∃ x, x = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt (‖v‖ ^ 2 + ‖v'‖ ^ 2) := ⟨_, rfl⟩
  have x2 : ‖u‖ ^ 2 + ‖w‖ ^ 2 = x ^ 2 := by rw [hx, Real.sq_sqrt (by positivity)]
  have y2 : ‖v‖ ^ 2 + ‖v'‖ ^ 2 = y ^ 2 := by rw [hy, Real.sq_sqrt (by positivity)]
  simp only [← hx, ← hy] at k
  simp only [y2] at k
  have k1 := (abs_le.1 (k a₀ b₀)).1
  have k2 := (abs_le.1 (k a₀ b₁)).1
  have k3 := (abs_le.1 (k a₁ b₀)).1
  have k4 := (abs_le.1 (k a₁ b₁)).2
  have h1 : 8 * ((βA + βB) * (x * y)) ≤ τ * (βA + βB) ^ 2 * x ^ 2 + 16 / τ * y ^ 2 := by
    have : 0 ≤ (τ * ((βA + βB) * x) - 4 * y) ^ 2 / τ := by positivity
    have e : (τ * ((βA + βB) * x) - 4 * y) ^ 2 / τ = τ * (βA + βB) ^ 2 * x ^ 2 + 16 / τ * y ^ 2 - 8 * ((βA + βB) * (x * y)) := by field_simp; ring
    linarith
  simp only [bellS]
  rw [x2, y2]
  clear k hx hy
  linarith

end Price

/-! ## D. A mirror with two strengths -/

/-- **What an atom goes through whose two paths see different strengths.** The mirror pulse has the shape `S₀'` for the atom that comes with the first
momentum and `S₁'` for the one with the second. After the flight the two moved parts meet at one place, where the splitting pulse has the shape `S`. The missed
parts are at two other places, where it has the shapes `S₀` and `S₁`. -/
noncomputable def pathPulses (S S₀ S₁ S₀' S₁' : PulseShape) (χ Δ : ℝ) (d₀ d₁ : ℂ) (φ : ℝ) : Branches :=
  ![wholePulse S Δ φ * !![0, d₀ * wholePulse S₁' Δ χ 0 1; d₁ * wholePulse S₀' Δ χ 1 0, 0], wholePulse S₀ Δ φ * !![d₀ * wholePulse S₀' Δ χ 0 0, 0; 0, 0],
    wholePulse S₁ Δ φ * !![0, 0; 0, d₁ * wholePulse S₁' Δ χ 1 1]]

section Path

variable (S S₀ S₁ : PulseShape) {S₀' S₁' : PulseShape} (χ Δ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1) (h₁ : ‖d₁‖ = 1) (φ : ℝ)
include h₀ h₁

/-- **No atom gets lost.** -/
theorem pathPulses_complete : (pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).Complete := by
  obtain ⟨a1, a2, -, a4⟩ := column_facts (wholePulse_mem S Δ φ)
  obtain ⟨b1, -, -, -⟩ := column_facts (wholePulse_mem S₀ Δ φ)
  obtain ⟨-, c2, -, -⟩ := column_facts (wholePulse_mem S₁ Δ φ)
  obtain ⟨m1, -, -, -⟩ := column_facts (wholePulse_mem S₀' Δ χ)
  obtain ⟨-, n2, -, -⟩ := column_facts (wholePulse_mem S₁' Δ χ)
  have e₀ : Complex.normSq d₀ = 1 := by rw [Complex.normSq_eq_norm_sq, h₀, one_pow]
  have e₁ : Complex.normSq d₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h₁, one_pow]
  constructor
  · simp only [pathPulses, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero, Complex.normSq_mul, e₀, e₁, one_mul, map_zero]
    linear_combination Complex.normSq (wholePulse S₀' Δ χ 1 0) * a2 + Complex.normSq (wholePulse S₀' Δ χ 0 0) * b1 + m1
  · simp only [pathPulses, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero, Complex.normSq_mul, e₀, e₁, one_mul, map_zero]
    linear_combination Complex.normSq (wholePulse S₁' Δ χ 0 1) * a1 + Complex.normSq (wholePulse S₁' Δ χ 1 1) * c2 + n2
  · have a4' := congrArg conj a4
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at a4'
    simp only [pathPulses, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero, map_mul, map_zero, zero_mul]
    linear_combination (conj d₁ * conj (wholePulse S₀' Δ χ 1 0) * (d₀ * wholePulse S₁' Δ χ 0 1)) * a4'

/-- **What the measurement of such an atom does.** Its biases are at most those of the splitting pulses, and its turn differs from the one behind a perfect
mirror by at most `a²`. Here `a` bounds the amplitude that each path misses, with half the difference of the two mirror pulses added. -/
theorem pathPulses_facts (s₀ : S₀'.IsSymmetric) (s₁ : S₁'.IsSymmetric) (hd : S₀'.duration = S₁'.duration) {a β : ℝ}
    (m₀ : mirrorMiss S₀' Δ + S₀'.mismatch S₁' / 2 ≤ a) (m₁ : mirrorMiss S₁' Δ + S₀'.mismatch S₁' / 2 ≤ a) (hβ : splitBias S Δ ≤ β) (hβ₀ : splitBias S₀ Δ ≤ β)
    (hβ₁ : splitBias S₁ Δ ≤ β) :
    (|(pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).bias₀| ≤ β ∧ |(pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).bias₁| ≤ β) ∧
      ‖(pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).turn - Complex.I * ph φ * conj (S.turn Δ) * (conj d₁ * d₀ * ph (-(2 * χ)))‖ ≤ a ^ 2 := by
  obtain ⟨-, -, a3, -⟩ := column_facts (wholePulse_mem S Δ φ)
  obtain ⟨a1, a2, -, -⟩ := column_facts (wholePulse_mem S Δ φ)
  obtain ⟨c1, c2, c3, -⟩ := column_facts (wholePulse_mem S₁ Δ φ)
  obtain ⟨m1, -, -, -⟩ := column_facts (wholePulse_mem S₀' Δ χ)
  obtain ⟨-, n2, -, -⟩ := column_facts (wholePulse_mem S₁' Δ χ)
  have e₀ : Complex.normSq d₀ = 1 := by rw [Complex.normSq_eq_norm_sq, h₀, one_pow]
  have e₁ : Complex.normSq d₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h₁, one_pow]
  have bS := bias_wholePulse S Δ φ
  have bS₀ := bias_wholePulse S₀ Δ φ
  have bS₁ := bias_wholePulse S₁ Δ φ
  have l := (S.abs_bias_le Δ).trans hβ
  have l₀ := (S₀.abs_bias_le Δ).trans hβ₀
  have l₁ := (S₁.abs_bias_le Δ).trans hβ₁
  have mix : ∀ {x y b b' : ℝ}, 0 ≤ x → 0 ≤ y → x + y = 1 → |b| ≤ β → |b'| ≤ β → |-(y * b) + x * b'| ≤ β := fun {x y b b'} hx hy hxy hb hb' => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
    calc _ ≤ y * β + x * β := add_le_add (mul_le_mul_of_nonneg_left hb hy) (mul_le_mul_of_nonneg_left hb' hx)
      _ = β := by rw [← add_mul, add_comm y, hxy, one_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have e : (pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).bias₀ = -(Complex.normSq (wholePulse S₀' Δ χ 1 0) * S.bias Δ) +
        Complex.normSq (wholePulse S₀' Δ χ 0 0) * S₀.bias Δ := by
      rw [← bS, ← bS₀, pulseBias, pulseBias]
      simp only [Branches.bias₀, pathPulses, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero, Complex.normSq_mul, e₀, e₁, one_mul, map_zero]
      linear_combination Complex.normSq (wholePulse S₀' Δ χ 1 0) * (2 * a3 - a1 - a2)
    rw [e]
    exact mix (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) m1 l l₀
  · have e : (pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).bias₁ = -(Complex.normSq (wholePulse S₁' Δ χ 0 1) * S.bias Δ) +
        Complex.normSq (wholePulse S₁' Δ χ 1 1) * S₁.bias Δ := by
      rw [← bS, ← bS₁, pulseBias, pulseBias]
      simp only [Branches.bias₁, pathPulses, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero, Complex.normSq_mul, e₀, e₁, one_mul, map_zero]
      linear_combination Complex.normSq (wholePulse S₁' Δ χ 1 1) * (c1 - 2 * c3 + c2)
    rw [e]
    exact mix (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (by rw [add_comm]; exact n2) l l₁
  · obtain ⟨y₀, hy₀⟩ : ∃ y : ℝ, S₀'.move Δ S₀'.duration = Complex.I * y := ⟨(S₀'.move Δ S₀'.duration).im, by
      apply Complex.ext <;> simp [S₀'.move_symm Δ s₀]⟩
    obtain ⟨y₁, hy₁⟩ : ∃ y : ℝ, S₁'.move Δ S₁'.duration = Complex.I * y := ⟨(S₁'.move Δ S₁'.duration).im, by
      apply Complex.ext <;> simp [S₁'.move_symm Δ s₁]⟩
    have sq : ∀ (S : PulseShape) {y : ℝ}, S.move Δ S.duration = Complex.I * y → 1 - y ^ 2 = ‖S.stay Δ S.duration‖ ^ 2 := fun S {y} hy => by
      have h := S.normSq_stay_add Δ S.end_mem
      rw [hy, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, one_mul, Complex.normSq_eq_norm_sq] at h
      linarith
    have q₀ := sq S₀' hy₀
    have q₁ := sq S₁' hy₁
    have g0 := S₀'.mismatch_nonneg S₁'
    have dy : |y₀ - y₁| ≤ S₀'.mismatch S₁' / 2 := by
      have h := PulseShape.end_sub_le_mismatch hd Δ Δ
      rw [sub_self, abs_zero, zero_div, zero_mul, zero_add] at h
      refine le_trans ?_ h
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs, hy₀, hy₁, ← mul_sub, ← Complex.ofReal_sub, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, one_mul]
      linarith [Complex.normSq_nonneg (S₀'.stay Δ S₀'.duration - S₁'.stay Δ S₁'.duration)]
    have z₀ := (S₀'.norm_stay_le Δ).trans (show _ ≤ a - S₀'.mismatch S₁' / 2 by rw [mirrorMiss] at m₀; linarith)
    have z₁ := (S₁'.norm_stay_le Δ).trans (show _ ≤ a - S₀'.mismatch S₁' / 2 by rw [mirrorMiss] at m₁; linarith)
    have e10 : wholePulse S₀' Δ χ 1 0 = ph χ * (Complex.I * y₀) := by rw [← hy₀]; rfl
    have e01 : wholePulse S₁' Δ χ 0 1 = -(ph (-χ) * conj (Complex.I * y₁)) := by rw [← hy₁]; rfl
    have tt : Complex.I * ph φ * conj (S.turn Δ) = conj (pulseTurn (wholePulse S Δ φ)) := by rw [turn_wholePulse, turn_splitter]; simp [conj_ph']
    have e2 : ph (-(2 * χ)) = ph (-χ) * ph (-χ) := by rw [← ph_add]; congr 1; ring
    have e : (pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).turn - conj (pulseTurn (wholePulse S Δ φ)) * (conj d₁ * d₀ * ph (-(2 * χ))) =
        ((y₀ * y₁ - 1 : ℝ) : ℂ) * (conj (pulseTurn (wholePulse S Δ φ)) * (conj d₁ * d₀ * ph (-(2 * χ)))) := by
      simp only [Branches.turn, pulseTurn, pathPulses, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero, map_mul, map_zero, zero_mul, sub_zero, map_sub,
        Complex.conj_conj, e10, e01, e2, Complex.conj_I, Complex.conj_ofReal, conj_ph']
      push_cast
      generalize wholePulse S Δ φ 0 0 = s00
      generalize wholePulse S Δ φ 0 1 = s01
      generalize wholePulse S Δ φ 1 0 = s10
      generalize wholePulse S Δ φ 1 1 = s11
      linear_combination (-(conj d₁ * d₀ * ph (-χ) * ph (-χ) * y₀ * y₁ * (conj s01 * s00 - conj s11 * s10))) * Complex.I_sq
    rw [tt, e, norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, h₀, h₁, norm_ph, Complex.norm_real, Real.norm_eq_abs]
    have t1 := norm_turn_le (wholePulse_mem S Δ φ)
    have dy2 := pow_le_pow_left₀ (abs_nonneg _) dy 2
    rw [sq_abs] at dy2
    have w₀ := pow_le_pow_left₀ (norm_nonneg _) z₀ 2
    have w₁ := pow_le_pow_left₀ (norm_nonneg _) z₁ 2
    have a0 := (norm_nonneg _).trans z₀
    have fin : |y₀ * y₁ - 1| ≤ a ^ 2 := by
      have e3 : y₀ * y₁ - 1 = -((‖S₀'.stay Δ S₀'.duration‖ ^ 2 + ‖S₁'.stay Δ S₁'.duration‖ ^ 2 + (y₀ - y₁) ^ 2) / 2) := by rw [← q₀, ← q₁]; ring
      rw [e3, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    calc _ ≤ |y₀ * y₁ - 1| * (1 * (1 * 1 * 1)) := by gcongr
      _ ≤ a ^ 2 := by linarith

end Path

end PhyslibColdAtoms.Scattering
