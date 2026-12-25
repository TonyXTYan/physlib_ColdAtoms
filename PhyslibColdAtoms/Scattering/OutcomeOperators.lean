/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DerivedBell
import PhyslibColdAtoms.Scattering.LadderCounts

/-!
# The outcomes of two atoms as operators on the pair before its pulses

## Overview

Long after the collision the counts of a pair with two momentum states for each atom are those of a model. This file writes them as mean values: for each laser phase of the first atom there is a Hermitian `2 × 2` matrix for each
momentum, `readout`, that gives the difference of its two outcomes. The second atom has its own. The correlation of both outcomes is the scalar product of the two vectors that they make of the pair.

## Key results

* `readout` : the matrix of one atom.
* `sum_branchProb_eq` : **the counts of the model are the mean values of two such matrices, one for each atom.**
* `sum_modelCount_first`, `sum_modelCount_second`, `sum_modelCount_both` : the same for the packets of a pair.

## Hypotheses

Those of the model in `LaserBeams`, which `AtomPlaces` derives.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. The matrix of one atom -/

/-- **The outcome of one atom as a matrix**, for the number `s i` that is read off for the outcome `i`. -/
noncomputable def readout (s : Fin 2 → ℝ) (U : Branches) (m n : Fin 2) : ℂ := ∑ k, ∑ i, (s i : ℂ) * (conj (U k i m) * U k i n)

lemma conj_readout (s : Fin 2 → ℝ) (U : Branches) (m n : Fin 2) : conj (readout s U m n) = readout s U n m := by
  simp only [readout, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-- No atom gets lost. -/
lemma readout_one {U : Branches} (h : U.Complete) (m n : Fin 2) : readout (fun _ => 1) U m n = if m = n then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1' := congrArg (fun x : ℝ => (x : ℂ)) h1
  have h2' := congrArg (fun x : ℝ => (x : ℂ)) h2
  have h3' := congrArg conj h3
  simp only [Complex.ofReal_sum, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.ofReal_one] at h1' h2'
  simp only [map_sum, map_add, map_mul, Complex.conj_conj, map_zero] at h3'
  fin_cases m <;> fin_cases n
  · simpa [readout, Fin.sum_univ_two] using h1'
  · simpa [readout, Fin.sum_univ_two] using h3
  · simp only [readout, Fin.sum_univ_two, Complex.ofReal_one, one_mul]
    simpa [mul_comm] using h3'
  · simpa [readout, Fin.sum_univ_two] using h2'

/-- **The counts of the model as mean values.** -/
theorem sum_branchProb_eq (s s' : Fin 2 → ℝ) (U V : Branches) (v : PairState) :
    ((∑ i, ∑ j, s i * s' j * branchProb U V v i j : ℝ) : ℂ) = ∑ m : Fin 2 × Fin 2, ∑ n : Fin 2 × Fin 2, readout s U m.1 n.1 * readout s' V m.2 n.2 * (conj (v m) * v n) := by
  have H : ∀ {ι : Type} [Fintype ι] (F : ι → Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ), ∑ i, ∑ m, ∑ n, F i m n = ∑ m, ∑ n, ∑ i, F i m n := fun F => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
  have swap : ∀ G : Fin 2 → Fin 2 → Fin 3 → Fin 3 → Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ, ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, G i j k l m n = ∑ m, ∑ n, ∑ i, ∑ j, ∑ k, ∑ l, G i j k l m n := fun G => by
    simp only [H (ι := Fin 3), H (ι := Fin 2)]
  have e1 : ∀ i j k l, (outProb (U k) (V l) v i j : ℂ) = ∑ m : Fin 2 × Fin 2, ∑ n : Fin 2 × Fin 2, conj (U k i m.1 * V l j m.2 * v m) * (U k i n.1 * V l j n.2 * v n) := fun i j k l => by
    rw [outProb, Complex.normSq_eq_conj_mul_self, Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul_sum]
    rfl
  simp only [branchProb, Complex.ofReal_sum, Complex.ofReal_mul, e1, Finset.mul_sum]
  rw [swap]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have order : ∀ F : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ, ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := fun F => by
    have c1 : ∀ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ j, F i j k l := fun i => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    simp only [c1]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [order, readout, readout, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul]
  ring

/-! ## B. The operators on the packets of a pair -/

section Packets

/-- A matrix for each momentum of the first atom. -/
noncomputable def matFirst (w : Fin 2 → Fin 2 → Space3 → ℂ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (m : Fin 2 × Fin 2) : Packet (Both Space3 Space3) :=
  ∑ n, mult (fun κ => w m.1 n κ.fst) (f (n, m.2))

/-- A matrix for each momentum of the second atom. -/
noncomputable def matSecond (w : Fin 2 → Fin 2 → Space3 → ℂ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (m : Fin 2 × Fin 2) : Packet (Both Space3 Space3) :=
  ∑ n, mult (fun κ => w m.2 n κ.snd) (f (m.1, n))

variable {w w' : Fin 2 → Fin 2 → Space3 → ℂ} (hw : ∀ m n, Tame (w m n)) (hw' : ∀ m n, Tame (w' m n))

include hw in
lemma matFirst_ae (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (m : Fin 2 × Fin 2) : matFirst w f m =ᵐ[volume] fun κ => ∑ n, w m.1 n κ.fst * f (n, m.2) κ := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun n => mult (fun κ : Both Space3 Space3 => w m.1 n κ.fst) (f (n, m.2)), ae_all_iff.2 fun n => coeFn_mult ((hw m.1 n).comp measurable_both.1) (f (n, m.2))] with κ h1 h2
  rw [matFirst, h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => h2 n

include hw in
lemma matSecond_ae (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (m : Fin 2 × Fin 2) : matSecond w f m =ᵐ[volume] fun κ => ∑ n, w m.2 n κ.snd * f (m.1, n) κ := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun n => mult (fun κ : Both Space3 Space3 => w m.2 n κ.snd) (f (m.1, n)), ae_all_iff.2 fun n => coeFn_mult ((hw m.2 n).comp measurable_both.2) (f (m.1, n))] with κ h1 h2
  rw [matSecond, h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => h2 n

include hw in
/-- Where there are no pairs, a matrix makes none. -/
lemma matFirst_off {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {D : Set (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (m : Fin 2 × Fin 2) : ∀ᵐ κ, κ ∉ D → matFirst w f m κ = 0 := by
  filter_upwards [matFirst_ae hw f m, ae_all_iff.2 hf] with κ h1 h2 h
  rw [h1]; exact Finset.sum_eq_zero fun n _ => by rw [h2 _ h, mul_zero]

include hw in
lemma matSecond_off {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {D : Set (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (m : Fin 2 × Fin 2) : ∀ᵐ κ, κ ∉ D → matSecond w f m κ = 0 := by
  filter_upwards [matSecond_ae hw f m, ae_all_iff.2 hf] with κ h1 h2 h
  rw [h1]; exact Finset.sum_eq_zero fun n _ => by rw [h2 _ h, mul_zero]

lemma sum_inner_eq (f g : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : ∑ m, ⟪f m, g m⟫_ℂ = ∫ κ, ∑ m, conj (f m κ) * g m κ := by
  have e : ∀ m, ⟪f m, g m⟫_ℂ = ∫ κ, conj (f m κ) * g m κ := fun m => by
    have := inner_mult (tame_const (X := Both Space3 Space3) 1) (f m) (g m)
    simpa only [mult_one, one_mul] using this
  have i : ∀ m, Integrable fun κ => conj (f m κ) * g m κ := fun m => by
    have := L2.integrable_inner (𝕜 := ℂ) (f m) (g m)
    refine this.congr (ae_of_all _ fun κ => ?_)
    simp only [RCLike.inner_apply]; ring
  rw [integral_finsetSum _ fun m _ => i m]
  exact Finset.sum_congr rfl fun m _ => e m

end Packets

/-! ## C. The counts of the model -/

section Counts

variable (A₁ A₂ : FlyingAtom) (φ₁ φ₂ : ℝ)

/-- The matrices of an atom in its two beams, for the laser phase `φ` of the splitting pulse. -/
noncomputable def FlyingAtom.readout (A : FlyingAtom) (φ : ℝ) (s : Fin 2 → ℝ) (m n : Fin 2) (κ : Space3) : ℂ := Scattering.readout s (A.branches 0 φ κ) m n

lemma FlyingAtom.tame_readout (A : FlyingAtom) (φ : ℝ) (s : Fin 2 → ℝ) (m n : Fin 2) : Tame (A.readout φ s m n) := by
  have t : ∀ k i, Tame fun κ => (s i : ℂ) * (conj (A.branches 0 φ κ k i m) * A.branches 0 φ κ k i n) := fun k i =>
    (tame_const _).mul ((A.tame_branches 0 φ k i m).conj.mul (A.tame_branches 0 φ k i n))
  have k := tame_sum Finset.univ fun k => tame_sum Finset.univ fun i => t k i
  exact k

lemma sum_integral_modelCount (s s' : Fin 2 → ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    ((∑ i, ∑ j, s i * s' j * ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ : ℝ) : ℂ) =
      ∫ κ : Both Space3 Space3, ∑ m : Fin 2 × Fin 2, ∑ n : Fin 2 × Fin 2, A₁.readout φ₁ s m.1 n.1 κ.fst * A₂.readout φ₂ s' m.2 n.2 κ.snd * (conj (f m κ) * f n κ) := by
  have e1 : ∀ i j, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j = modelWave A₁ A₂ φ₁ φ₂ 0 (fun n => f n) i j := fun i j => by
    funext κ
    rw [modelCount, modelWave]
    congr 1
    funext n
    simp [pairAt, ph]
  have it : ∀ i j, Integrable (modelWave A₁ A₂ φ₁ φ₂ 0 (fun n => f n) i j) := fun i j => integrable_modelWave A₁ A₂ φ₁ φ₂ 0 f i j
  simp only [e1, ← integral_const_mul]
  have r : ∑ i, ∑ j, ∫ κ, s i * s' j * modelWave A₁ A₂ φ₁ φ₂ 0 (fun n => f n) i j κ = ∫ κ, ∑ i, ∑ j, s i * s' j * modelWave A₁ A₂ φ₁ φ₂ 0 (fun n => f n) i j κ := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (it i j).const_mul _]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => (it i j).const_mul _).symm
  rw [r, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun κ => sum_branchProb_eq s s' _ _ _)

/-- **The outcome of the first atom** is a mean value. -/
theorem sum_modelCount_first (s : Fin 2 → ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    ((∑ i, ∑ j, s i * ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ : ℝ) : ℂ) = ∑ m, ⟪f m, matFirst (A₁.readout φ₁ s) f m⟫_ℂ := by
  have h := sum_integral_modelCount A₁ A₂ φ₁ φ₂ s (fun _ => 1) f
  simp only [mul_one] at h
  rw [h, sum_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 (matFirst_ae (A₁.tame_readout φ₁ s) f)] with κ hκ
  refine Finset.sum_congr rfl fun m _ => ?_
  have one : ∀ a b, A₂.readout φ₂ (fun _ => 1) a b κ.snd = if a = b then 1 else 0 := fun a b => readout_one (A₂.branches_complete 0 φ₂ κ.snd) a b
  rw [hκ m, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [one]
  rw [Finset.sum_eq_single m.2 (fun b _ hb => by simp [Ne.symm hb]) fun h => absurd (Finset.mem_univ _) h]
  simp only [ite_true]; ring

/-- **The outcome of the second atom.** -/
theorem sum_modelCount_second (s : Fin 2 → ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    ((∑ i, ∑ j, s j * ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ : ℝ) : ℂ) = ∑ m, ⟪f m, matSecond (A₂.readout φ₂ s) f m⟫_ℂ := by
  have h := sum_integral_modelCount A₁ A₂ φ₁ φ₂ (fun _ => 1) s f
  simp only [one_mul] at h
  rw [h, sum_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 (matSecond_ae (A₂.tame_readout φ₂ s) f)] with κ hκ
  refine Finset.sum_congr rfl fun m _ => ?_
  have one : ∀ a b, A₁.readout φ₁ (fun _ => 1) a b κ.fst = if a = b then 1 else 0 := fun a b => readout_one (A₁.branches_complete 0 φ₁ κ.fst) a b
  rw [hκ m, Finset.mul_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [one]
  rw [Finset.sum_eq_single m.1 (fun b _ hb => by simp [Ne.symm hb]) fun h => absurd (Finset.mem_univ _) h]
  simp only [ite_true]; ring

/-- **The correlation of both outcomes** is the scalar product of what the two atoms make of the pair, each with its own laser phase. -/
theorem sum_modelCount_both (s s' : Fin 2 → ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    ((∑ i, ∑ j, s i * s' j * ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ : ℝ) : ℂ) =
      ∑ m, ⟪matFirst (A₁.readout φ₁ s) f m, matSecond (A₂.readout φ₂ s') f m⟫_ℂ := by
  rw [sum_integral_modelCount, sum_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 (matFirst_ae (A₁.tame_readout φ₁ s) f), ae_all_iff.2 (matSecond_ae (A₂.tame_readout φ₂ s') f)] with κ h1 h2
  have c : ∀ a b, conj (A₁.readout φ₁ s a b κ.fst) = A₁.readout φ₁ s b a κ.fst := fun a b => conj_readout _ _ _ _
  simp only [h1, h2, map_sum, map_mul, c, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have : ∀ F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ, ∑ b, ∑ a, ∑ c, ∑ d, F a b c d = ∑ c, ∑ b, ∑ a, ∑ d, F a b c d := fun F => by
    simp only [Fin.sum_univ_two]; ring
  rw [this]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  ring

end Counts

end PhyslibColdAtoms.Scattering
