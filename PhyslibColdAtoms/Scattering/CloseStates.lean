/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DerivedBell
import PhyslibColdAtoms.Scattering.LadderMotion

/-!
# How much `S` changes with the amplitudes of a pair

## Overview

For pairs accepted in the region `D`, the correlation is `cos 2γ`, where `γ` is the angle between
the accepted state and the subspace of agreeing outcomes. Write `P = total (counts D g₀) > 0` for
the reference accepted count. If `sizeOf₂ (g - g₀) ≤ x √P`, the correlation changes by at most
`2x` whenever both totals are positive. The four settings together then cost at most `8x` in `S`.
An error small compared with the full state may be large compared with `√P`.

Multiplying all four counts at one setting by the same positive factor leaves their ratio unchanged.
Acceptance that depends on the outcome can change the correlation. This conditional bound gives no
guarantee of fair sampling.

The same holds for the mean counts of trials that differ in some way, when the amplitudes of each trial are close to the same ones.

## Key results

* `abs_corr_sub_le` : **one correlation changes by at most `2x`.**
* `abs_mean_corr_sub_le` : the same for the mean counts of trials that differ.
* `abs_countCHSH_sub_le` : **`S` changes by at most `8x`.**

## Hypotheses

The counts are those of atoms with a momentum in a region `D`. For the mean, they are measurable functions of the trial.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. The angle -/

/-- Two lengths and two others, in the mean square. -/
lemma sqrt_sub_sq_le (u v u' v' : ℝ) : (Real.sqrt (u ^ 2 + v ^ 2) - Real.sqrt (u' ^ 2 + v' ^ 2)) ^ 2 ≤ (u - u') ^ 2 + (v - v') ^ 2 := by
  have h1 := Real.sq_sqrt (show 0 ≤ u ^ 2 + v ^ 2 by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ u' ^ 2 + v' ^ 2 by positivity)
  have h3 : u * u' + v * v' ≤ Real.sqrt (u ^ 2 + v ^ 2) * Real.sqrt (u' ^ 2 + v' ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    linarith [sq_nonneg (u * v' - v * u'), show (u ^ 2 + v ^ 2) * (u' ^ 2 + v' ^ 2) = (u * u' + v * v') ^ 2 + (u * v' - v * u') ^ 2 by ring]
  linarith [sub_sq (Real.sqrt (u ^ 2 + v ^ 2)) (Real.sqrt (u' ^ 2 + v' ^ 2)), sub_sq u u', sub_sq v v']

/-- **The cosine of twice an angle** changes by at most `2x` when the vector changes by at most the part `x` of its length. -/
lemma abs_cos_two_le {a b a' b' x : ℝ} (x0 : 0 ≤ x) (h : (a - a') ^ 2 + (b - b') ^ 2 ≤ x ^ 2 * (a' ^ 2 + b' ^ 2)) :
    |(a ^ 2 - b ^ 2) * (a' ^ 2 + b' ^ 2) - (a' ^ 2 - b' ^ 2) * (a ^ 2 + b ^ 2)| ≤ 2 * x * (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) := by
  have s0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have s0' : 0 ≤ a' ^ 2 + b' ^ 2 := by positivity
  have k1 : (a * b' - a' * b) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 * (a' ^ 2 + b' ^ 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h s0)
    linarith [sq_nonneg (a * (a - a') + b * (b - b')), show (a ^ 2 + b ^ 2) * ((a - a') ^ 2 + (b - b') ^ 2) = (a * b' - a' * b) ^ 2 + (a * (a - a') + b * (b - b')) ^ 2 by ring]
  have k2 : (a * b' + a' * b) ^ 2 ≤ (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) := by
    linarith [sq_nonneg (a * a' - b * b'), show (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) = (a * b' + a' * b) ^ 2 + (a * a' - b * b') ^ 2 by ring]
  have k3 : ((a * b' - a' * b) * (a * b' + a' * b)) ^ 2 ≤ (x * (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2)) ^ 2 := by
    rw [mul_pow]
    refine (mul_le_mul k1 k2 (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  have k4 := abs_le_of_sq_le_sq k3 (by positivity)
  rw [show (a ^ 2 - b ^ 2) * (a' ^ 2 + b' ^ 2) - (a' ^ 2 - b' ^ 2) * (a ^ 2 + b ^ 2) = 2 * ((a * b' - a' * b) * (a * b' + a' * b)) by ring, abs_mul, abs_two]
  linarith

/-! ## B. The counts of a pair -/

/-- All pairs that are counted. -/
def total (N : Fin 2 → Fin 2 → ℝ) : ℝ := N 0 0 + N 0 1 + N 1 0 + N 1 1

lemma abs_corr_le {N : Fin 2 → Fin 2 → ℝ} (h : ∀ i j, 0 ≤ N i j) : |corr N| ≤ total N := by
  unfold corr total
  have := h 0 0; have := h 0 1; have := h 1 0; have := h 1 1
  rw [abs_le]; constructor <;> linarith

lemma abs_corr_div_le {N : Fin 2 → Fin 2 → ℝ} (h : ∀ i j, 0 ≤ N i j) : |corr N / total N| ≤ 1 := by
  have := abs_corr_le h
  rw [abs_div]
  exact div_le_one_of_le₀ (this.trans (le_abs_self _)) (abs_nonneg _)

section Counts

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}

/-- The four counts of a pair. -/
noncomputable def counts (D : Set S) (g : Fin 2 × Fin 2 → Packet S) (i j : Fin 2) : ℝ := countIn D (g (i, j))

lemma countIn_nonneg (D : Set S) (f : Packet S) : 0 ≤ countIn D f := integral_nonneg fun _ => sq_nonneg _

variable {g g₀ : Fin 2 × Fin 2 → Packet S} {x : ℝ}

/-- The lengths of the parts that agree and that differ, before and after the change. -/
lemma counts_close (mD : MeasurableSet D) (g g₀ : Fin 2 × Fin 2 → Packet S) : ∃ a b a' b' : ℝ, a ^ 2 = counts D g 0 0 + counts D g 1 1 ∧ b ^ 2 = counts D g 0 1 + counts D g 1 0 ∧
    a' ^ 2 = counts D g₀ 0 0 + counts D g₀ 1 1 ∧ b' ^ 2 = counts D g₀ 0 1 + counts D g₀ 1 0 ∧ (a - a') ^ 2 + (b - b') ^ 2 ≤ sizeOf₂ (g - g₀) ^ 2 := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Packet S →L[ℂ] Packet S, P = mult (D.indicator fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have nP : ∀ y, ‖P y‖ ≤ ‖y‖ := fun y => by
    rw [hP]
    exact (norm_mult_le (measurable_const.indicator mD) (C := 1) (fun x => by by_cases h : x ∈ D <;> simp [h]) y).trans_eq (one_mul _)
  have e : ∀ (h : Fin 2 × Fin 2 → Packet S) i j, counts D h i j = ‖P (h (i, j))‖ ^ 2 := fun h i j => by rw [counts, countIn_eq mD, hP]
  have d : ∀ i j, (‖P (g (i, j))‖ - ‖P (g₀ (i, j))‖) ^ 2 ≤ ‖(g - g₀) (i, j)‖ ^ 2 := fun i j => by
    refine sq_le_sq' ?_ ?_ <;> have k := (abs_norm_sub_norm_le (P (g (i, j))) (P (g₀ (i, j)))).trans ((congrArg norm (map_sub P _ _).symm).trans_le (nP _))
    · exact (abs_le.1 k).1
    · exact (abs_le.1 k).2
  refine ⟨Real.sqrt (‖P (g (0, 0))‖ ^ 2 + ‖P (g (1, 1))‖ ^ 2), Real.sqrt (‖P (g (0, 1))‖ ^ 2 + ‖P (g (1, 0))‖ ^ 2), Real.sqrt (‖P (g₀ (0, 0))‖ ^ 2 + ‖P (g₀ (1, 1))‖ ^ 2),
    Real.sqrt (‖P (g₀ (0, 1))‖ ^ 2 + ‖P (g₀ (1, 0))‖ ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  iterate 4 rw [Real.sq_sqrt (by positivity), e, e]
  refine (add_le_add (sqrt_sub_sq_le _ _ _ _) (sqrt_sub_sq_le _ _ _ _)).trans ?_
  rw [sizeOf₂, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  linarith [d 0 0, d 0 1, d 1 0, d 1 1]

/-- **The error in the correlation times the new accepted count** is at most `2x` times that
count. The reference count in `D` is positive and its square root sets the amplitude scale. -/
theorem abs_corr_sub_le (mD : MeasurableSet D) (x0 : 0 ≤ x) (hT : 0 < total (counts D g₀)) (h : sizeOf₂ (g - g₀) ≤ x * Real.sqrt (total (counts D g₀))) :
    |corr (counts D g) - corr (counts D g₀) / total (counts D g₀) * total (counts D g)| ≤ 2 * x * total (counts D g) := by
  obtain ⟨a, b, a', b', h1, h2, h3, h4, h5⟩ := counts_close mD g g₀
  have t1 : a ^ 2 + b ^ 2 = total (counts D g) := by rw [h1, h2, total]; ring
  have t2 : a' ^ 2 + b' ^ 2 = total (counts D g₀) := by rw [h3, h4, total]; ring
  have c1 : a ^ 2 - b ^ 2 = corr (counts D g) := by rw [h1, h2, corr]; ring
  have c2 : a' ^ 2 - b' ^ 2 = corr (counts D g₀) := by rw [h3, h4, corr]; ring
  have k := abs_cos_two_le (a := a) (b := b) (a' := a') (b' := b') x0 (h5.trans ((pow_le_pow_left₀ (sizeOf₂_nonneg _) h 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hT.le, t2])))
  rw [t1, t2, c1, c2] at k
  have e : corr (counts D g) - corr (counts D g₀) / total (counts D g₀) * total (counts D g) =
      (corr (counts D g) * total (counts D g₀) - corr (counts D g₀) * total (counts D g)) / total (counts D g₀) := by field_simp
  rw [e, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  exact k

/-- When less than all amplitudes change, some pairs are left. -/
lemma one_le_of_total_eq_zero (mD : MeasurableSet D) (hT : 0 < total (counts D g₀)) (h : sizeOf₂ (g - g₀) ≤ x * Real.sqrt (total (counts D g₀))) (x0 : 0 ≤ x)
    (h0 : total (counts D g) = 0) : 1 ≤ x := by
  obtain ⟨a, b, a', b', h1, h2, h3, h4, h5⟩ := counts_close mD g g₀
  have t1 : a ^ 2 + b ^ 2 = 0 := by rw [h1, h2, ← h0, total]; ring
  have t2 : a' ^ 2 + b' ^ 2 = total (counts D g₀) := by rw [h3, h4, total]; ring
  have ea : a = 0 := by have := sq_nonneg b; have := sq_nonneg a; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have eb : b = 0 := by have := sq_nonneg b; have := sq_nonneg a; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have k := h5.trans ((pow_le_pow_left₀ (sizeOf₂_nonneg _) h 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hT.le]))
  rw [ea, eb, zero_sub, zero_sub, neg_sq, neg_sq, t2] at k
  have : 1 ≤ x ^ 2 := le_of_mul_le_mul_right (by linarith) hT
  exact (one_le_sq_iff₀ x0).1 this

/-- **One correlation from the mean counts of trials that differ** is within `2x` of the one without the changes, when the amplitudes of each trial change by at most the part `x`. -/
theorem abs_mean_corr_sub_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → Fin 2 × Fin 2 → Packet S} (mD : MeasurableSet D) (x0 : 0 ≤ x)
    (hT : 0 < total (counts D g₀)) (h : ∀ ω, sizeOf₂ (g ω - g₀) ≤ x * Real.sqrt (total (counts D g₀))) (hg : ∀ i j, AEStronglyMeasurable (fun ω => counts D (g ω) i j) ν) :
    |corr (fun i j => ∫ ω, counts D (g ω) i j ∂ν) / total (fun i j => ∫ ω, counts D (g ω) i j ∂ν) - corr (counts D g₀) / total (counts D g₀)| ≤ 2 * x := by
  have pos : ∀ ω i j, 0 ≤ counts D (g ω) i j := fun ω i j => countIn_nonneg _ _
  have i1 : ∀ i j, Integrable (fun ω => counts D (g ω) i j) ν := fun i j => by
    refine Integrable.of_bound (hg i j) ((x * Real.sqrt (total (counts D g₀)) + ‖g₀ (i, j)‖) ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (pos ω i j), counts]
    have k1 : countIn D (g ω (i, j)) ≤ ‖g ω (i, j)‖ ^ 2 := by
      have k := abs_countIn_sub_le mD (g ω (i, j)) 0
      have z : countIn D (0 : Packet S) = 0 := by rw [countIn_eq mD]; simp
      rw [z, sub_zero, sub_zero, norm_zero, add_zero, abs_of_nonneg (countIn_nonneg D _)] at k
      rwa [sq]
    refine k1.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have k2 := (norm_le_sizeOf₂ (g ω - g₀) (i, j)).trans (h ω)
    have k3 := norm_le_norm_add_norm_sub' (g ω (i, j)) (g₀ (i, j))
    rw [Pi.sub_apply] at k2
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = corr (counts D g₀) / total (counts D g₀) := ⟨_, rfl⟩
  have c1 : |c| ≤ 1 := by rw [hc]; exact abs_corr_div_le fun i j => countIn_nonneg _ _
  have eT : total (fun i j => ∫ ω, counts D (g ω) i j ∂ν) = ∫ ω, total (counts D (g ω)) ∂ν := by
    simp only [total]
    have j1 : Integrable (fun ω => counts D (g ω) 0 0 + counts D (g ω) 0 1) ν := (i1 0 0).add (i1 0 1)
    have j2 : Integrable (fun ω => counts D (g ω) 0 0 + counts D (g ω) 0 1 + counts D (g ω) 1 0) ν := j1.add (i1 1 0)
    rw [integral_add j2 (i1 1 1), integral_add j1 (i1 1 0), integral_add (i1 0 0) (i1 0 1)]
  have eC : corr (fun i j => ∫ ω, counts D (g ω) i j ∂ν) = ∫ ω, corr (counts D (g ω)) ∂ν := by
    simp only [corr]
    have j1 : Integrable (fun ω => counts D (g ω) 0 0 + counts D (g ω) 1 1) ν := (i1 0 0).add (i1 1 1)
    have j2 : Integrable (fun ω => counts D (g ω) 0 0 + counts D (g ω) 1 1 - counts D (g ω) 0 1) ν := j1.sub (i1 0 1)
    rw [integral_sub j2 (i1 1 0), integral_sub j1 (i1 0 1), integral_add (i1 0 0) (i1 1 1)]
  have iT : Integrable (fun ω => total (counts D (g ω))) ν := (((i1 0 0).add (i1 0 1)).add (i1 1 0)).add (i1 1 1)
  have iC : Integrable (fun ω => corr (counts D (g ω))) ν := (((i1 0 0).add (i1 1 1)).sub (i1 0 1)).sub (i1 1 0)
  have T0 : ∀ ω, 0 ≤ total (counts D (g ω)) := fun ω => (abs_nonneg _).trans (abs_corr_le (pos ω))
  have key : |corr (fun i j => ∫ ω, counts D (g ω) i j ∂ν) - c * total (fun i j => ∫ ω, counts D (g ω) i j ∂ν)| ≤ 2 * x * total (fun i j => ∫ ω, counts D (g ω) i j ∂ν) := by
    rw [eT, eC, ← integral_const_mul, ← integral_const_mul, ← integral_sub iC (iT.const_mul c)]
    refine (abs_integral_le_integral_abs).trans (integral_mono (iC.sub (iT.const_mul c)).abs (iT.const_mul _) fun ω => ?_)
    rw [hc]
    exact abs_corr_sub_le mD x0 hT (h ω)
  rw [← hc]
  have N0 : 0 ≤ total (fun i j => ∫ ω, counts D (g ω) i j ∂ν) := by rw [eT]; exact integral_nonneg T0
  rcases N0.eq_or_lt with h0 | h0
  · rw [← h0, div_zero, zero_sub, abs_neg]
    have z : (fun ω => total (counts D (g ω))) =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg T0 iT).1 (by rw [← eT, ← h0])
    obtain ⟨ω, hω⟩ := z.exists
    linarith [one_le_of_total_eq_zero mD hT (h ω) x0 hω]
  · have e : corr (fun i j => ∫ ω, counts D (g ω) i j ∂ν) / total (fun i j => ∫ ω, counts D (g ω) i j ∂ν) - c =
        (corr (fun i j => ∫ ω, counts D (g ω) i j ∂ν) - c * total (fun i j => ∫ ω, counts D (g ω) i j ∂ν)) / total (fun i j => ∫ ω, counts D (g ω) i j ∂ν) := by field_simp
    rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    exact key

/-- **`S` changes by at most `8x`** when each correlation changes by at most `2x`. -/
lemma abs_countCHSH_sub_le {N N' : ℝ → ℝ → Fin 2 → Fin 2 → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (h : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), |corr (N φ₁ φ₂) / total (N φ₁ φ₂) - corr (N' φ₁ φ₂) / total (N' φ₁ φ₂)| ≤ 2 * x) :
    |countCHSH N a₀ a₁ b₀ b₁ - countCHSH N' a₀ a₁ b₀ b₁| ≤ 8 * x := by
  have k := fun φ₁ h1 φ₂ h2 => abs_le.1 (h φ₁ h1 φ₂ h2)
  have m : a₀ ∈ ({a₀, a₁} : Set ℝ) := by simp
  have m' : a₁ ∈ ({a₀, a₁} : Set ℝ) := by simp
  have n : b₀ ∈ ({b₀, b₁} : Set ℝ) := by simp
  have n' : b₁ ∈ ({b₀, b₁} : Set ℝ) := by simp
  have k1 := k _ m _ n; have k2 := k _ m _ n'; have k3 := k _ m' _ n; have k4 := k _ m' _ n'
  unfold countCHSH bellS
  unfold total at k1 k2 k3 k4
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]

end Counts

end PhyslibColdAtoms.Scattering
