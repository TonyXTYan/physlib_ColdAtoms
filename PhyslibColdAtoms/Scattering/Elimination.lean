/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KnownPlace

/-!
# States far from resonance follow the others

## Overview

Light couples some states of an atom (`i`) to others (`k`) that lie the detuning `D` away. The states `k` then hold the amplitude `D⁻¹ ∑ c_ki a_i` at each time, up to what changes during the time `1/D`. This file bounds the
difference for finitely many states and any pulse shape, so that the far states can be left out of the equation of motion.

## Key results

* `follow` : the amplitude of the far states, `twoSteps` : what the light then does to the near ones.
* `elimination` : **a guess for the near states that solves the equation without the far ones is close to the solution with them**.

## Hypotheses

The pulse is smooth from its start to its end. It may start and end at once.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology ComplexConjugate InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- A list of amplitudes as a vector. -/
noncomputable abbrev vec (a : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 a

lemma norm_vec (a : ι → ℂ) : ‖vec a‖ = √(∑ i, ‖a i‖ ^ 2) := EuclideanSpace.norm_eq _

lemma norm_vec_mono {a : ι → ℂ} {x : ι → ℝ} (h : ∀ i, ‖a i‖ ≤ x i) : ‖vec a‖ ≤ √(∑ i, x i ^ 2) := by
  rw [norm_vec]; exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

/-- The couplings `c` add at most the factor `w`, whatever their phases. -/
def Band (c : ι → ι → ℂ) (w : ℝ) : Prop := ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → √(∑ k, (∑ i, ‖c k i‖ * x i) ^ 2) ≤ w * √(∑ i, x i ^ 2)

/-- Couplings with small rows and columns. -/
lemma band_of_sums {c : ι → ι → ℂ} {w : ℝ} (w0 : 0 ≤ w) (row : ∀ k, ∑ i, ‖c k i‖ ≤ w) (col : ∀ i, ∑ k, ‖c k i‖ ≤ w) : Band c w := fun x _ =>
  sqrt_sum_sq_le (fun _ _ => norm_nonneg _) row col w0 x

lemma band_flip {c : ι → ι → ℂ} {w : ℝ} (w0 : 0 ≤ w) (row : ∀ k, ∑ i, ‖c k i‖ ≤ w) (col : ∀ i, ∑ k, ‖c k i‖ ≤ w) : Band (fun i k => conj (c k i)) w :=
  band_of_sums w0 (fun i => by simpa using col i) fun k => by simpa using row k

lemma Band.norm_le {c : ι → ι → ℂ} {w : ℝ} (h : Band c w) {q : ι → ι → ℂ} {r : ℝ} (a : ι → ℂ) (hq : ∀ k i, ‖q k i * a i‖ ≤ r * (‖c k i‖ * ‖a i‖)) (r0 : 0 ≤ r) :
    ‖vec fun k => ∑ i, q k i * a i‖ ≤ r * w * ‖vec a‖ := by
  refine (norm_vec_mono (x := fun k => r * ∑ i, ‖c k i‖ * ‖a i‖) fun k => (norm_sum_le _ _).trans ?_).trans ?_
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hq k i
  · simp only [mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq r0, mul_assoc, norm_vec]
    exact mul_le_mul_of_nonneg_left (h _ fun i => norm_nonneg _) r0

/-- **The amplitude of the far states**, which follow the near ones. -/
noncomputable def follow (D : ℝ) (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (k : ι) : ℂ := (D : ℂ)⁻¹ * ∑ i, c k i * ph (s * (E k - E i)) * y i

lemma norm_follow_le {D w : ℝ} (hD : 0 < D) (E : ι → ℝ) {c : ι → ι → ℂ} (h : Band c w) (s : ℝ) (y : ι → ℂ) : ‖vec (follow D E c s y)‖ ≤ w / D * ‖vec y‖ := by
  have e : vec (follow D E c s y) = (D : ℂ)⁻¹ • vec fun k => ∑ i, (c k i * ph (s * (E k - E i))) * y i := by ext k; simp [follow]
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le]
  have k := h.norm_le (q := fun k i => c k i * ph (s * (E k - E i))) (r := 1) y (fun k i => by rw [norm_mul, norm_mul, norm_ph]; linarith) zero_le_one
  rw [one_mul] at k
  calc _ ≤ D⁻¹ * (w * ‖vec y‖) := mul_le_mul_of_nonneg_left k (inv_nonneg.2 hD.le)
    _ = _ := by ring

/-- **Two steps over the far states**: what the light does to the near states when the far ones follow them. -/
noncomputable def twoSteps (D : ℝ) (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (i : ι) : ℂ := -Complex.I * ∑ j, conj (c j i) * ph (s * (E i - E j)) * follow D E c s y j

lemma follow_add (D : ℝ) (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (y z : ι → ℂ) (k : ι) : follow D E c s (y + z) k = follow D E c s y k + follow D E c s z k := by
  simp only [follow, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma twoSteps_add (D : ℝ) (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (y z : ι → ℂ) (i : ι) : twoSteps D E c s (y + z) i = twoSteps D E c s y i + twoSteps D E c s z i := by
  simp only [twoSteps, follow_add, mul_add, Finset.sum_add_distrib]

lemma norm_twoSteps_le {D w : ℝ} (hD : 0 < D) (w0 : 0 ≤ w) (E : ι → ℝ) {c : ι → ι → ℂ} (h : Band c w) (h' : Band (fun i k => conj (c k i)) w) (s : ℝ) (y : ι → ℂ) :
    ‖vec (twoSteps D E c s y)‖ ≤ w ^ 2 / D * ‖vec y‖ := by
  have e : vec (twoSteps D E c s y) = (-Complex.I) • vec fun i => ∑ j, (conj (c j i) * ph (s * (E i - E j))) * follow D E c s y j := by ext k; simp [twoSteps]
  rw [e, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have k := h'.norm_le (q := fun i j => conj (c j i) * ph (s * (E i - E j))) (r := 1) (follow D E c s y) (fun k i => by rw [norm_mul, norm_mul, norm_ph]; linarith) zero_le_one
  rw [one_mul] at k
  calc _ ≤ w * (w / D * ‖vec y‖) := k.trans (mul_le_mul_of_nonneg_left (norm_follow_le hD E h s y) w0)
    _ = _ := by ring

/-- Two steps, with the sum over the far states first. -/
lemma twoSteps_eq (D : ℝ) (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (i : ι) :
    twoSteps D E c s y i = -Complex.I * ∑ l, (D : ℂ)⁻¹ * (∑ j, conj (c j i) * c j l) * ph (s * (E i - E l)) * y l := by
  have p : ∀ j l, ph (s * (E i - E j)) * ph (s * (E j - E l)) = ph (s * (E i - E l)) := fun j l => by rw [← ph_add]; congr 1; ring
  simp only [twoSteps, follow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← p j l]; ring

/-- What the light does to all states. -/
noncomputable def lightRate (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (a : ι → ℂ) (i : ι) : ℂ := -Complex.I * ∑ j, (c i j + conj (c j i)) * ph (s * (E i - E j)) * a j

lemma re_inner_lightRate (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (a : ι → ℂ) : (⟪vec a, vec (lightRate E c s a)⟫_ℂ).re = 0 :=
  re_inner_hermitian (H := fun i j => (c i j + conj (c j i)) * ph (s * (E i - E j))) (fun i k => by
    rw [map_mul, map_add, Complex.conj_conj, conj_ph, add_comm]; congr 2; ring) (vec a)

lemma lightRate_sub (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (a b : ι → ℂ) : lightRate E c s (a - b) = lightRate E c s a - lightRate E c s b := by
  funext i
  simp only [lightRate, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- What `follow` misses: the slopes of the couplings and of the near states, and the spread `E k - E i + D` of the energies. -/
noncomputable def lag (D : ℝ) (E : ι → ℝ) (c c' : ι → ι → ℂ) (s : ℝ) (y y' : ι → ℂ) (k : ι) : ℂ :=
  (D : ℂ)⁻¹ * ∑ i, ((c' k i * ph (s * (E k - E i)) + Complex.I * (E k - E i + D : ℝ) * (c k i * ph (s * (E k - E i)))) * y i + c k i * ph (s * (E k - E i)) * y' i)

/-- The slope of `follow` in time. -/
lemma hasDerivWithinAt_follow {D : ℝ} (D0 : D ≠ 0) (E : ι → ℝ) {c c' : ℝ → ι → ι → ℂ} {y : ℝ → ι → ℂ} {y' : ι → ℂ} {s : ℝ} (dc : ∀ k i, HasDerivAt (fun s => c s k i) (c' s k i) s)
    (dy : HasDerivWithinAt y y' (Ici s) s) : HasDerivWithinAt (fun s => follow D E (c s) s (y s)) (fun k => lag D E (c s) (c' s) s (y s) y' k - Complex.I * ∑ i, c s k i * ph (s * (E k - E i)) * y s i) (Ici s) s := by
  refine hasDerivWithinAt_pi.2 fun k => ?_
  have dp : ∀ i, HasDerivAt (fun s : ℝ => ph (s * (E k - E i))) (ph (s * (E k - E i)) * (Complex.I * (E k - E i : ℝ))) s := fun i => by
    have h := (((hasDerivAt_id s).mul_const (E k - E i)).ofReal_comp.mul_const Complex.I).cexp
    refine h.congr_deriv ?_
    simp only [ph, id, one_mul]; ring
  have h := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (((dc k i).mul (dp i)).hasDerivWithinAt (s := Ici s)).mul (hasDerivWithinAt_pi.1 dy i)).const_mul ((D : ℂ)⁻¹)
  refine h.congr_deriv ?_
  have D1 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D0
  rw [lag, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply]
  push_cast
  field_simp
  ring

lemma norm_lag_le {D w w' ν : ℝ} (hD : 0 < D) {E : ι → ℝ} {c c' : ι → ι → ℂ} (h : Band c w) (h' : Band c' w') (ν0 : 0 ≤ ν) (s : ℝ) {y : ι → ℂ} (y' : ι → ℂ)
    (hν : ∀ k i, c k i ≠ 0 → y i ≠ 0 → |E k - E i + D| ≤ ν) : ‖vec (lag D E c c' s y y')‖ ≤ ((w' + ν * w) * ‖vec y‖ + w * ‖vec y'‖) / D := by
  have e : vec (lag D E c c' s y y') = (D : ℂ)⁻¹ • ((vec fun k => ∑ i, (c' k i * ph (s * (E k - E i))) * y i) + (vec fun k => ∑ i, (Complex.I * (E k - E i + D : ℝ) * (c k i * ph (s * (E k - E i)))) * y i) +
      vec fun k => ∑ i, (c k i * ph (s * (E k - E i))) * y' i) := by
    ext k
    simp only [lag, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have k1 := h'.norm_le (q := fun k i => c' k i * ph (s * (E k - E i))) (r := 1) y (fun k i => by rw [norm_mul, norm_mul, norm_ph]; linarith) zero_le_one
  have k2 := h.norm_le (q := fun k i => Complex.I * (E k - E i + D : ℝ) * (c k i * ph (s * (E k - E i)))) (r := ν) y (fun k i => by
    simp only [norm_mul, norm_ph, Complex.norm_I, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases hc : c k i = 0
    · simp [hc]
    by_cases hy : y i = 0
    · simp [hy]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hν k i hc hy) (by positivity)) ν0
  have k3 := h.norm_le (q := fun k i => c k i * ph (s * (E k - E i))) (r := 1) y' (fun k i => by rw [norm_mul, norm_mul, norm_ph]; linarith) zero_le_one
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add₃_le).trans ?_) (inv_nonneg.2 hD.le)
  linarith

/-- Further couplings `K` between the states. -/
noncomputable def through (K : ι → ι → ℂ) (a : ι → ℂ) (i : ι) : ℂ := -Complex.I * ∑ j, K i j * a j

lemma through_sub (K : ι → ι → ℂ) (a b : ι → ℂ) : through K (a - b) = through K a - through K b := by
  funext i
  simp only [through, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma through_add (K : ι → ι → ℂ) (a b : ι → ℂ) : through K (a + b) = through K a + through K b := by
  funext i
  simp only [through, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- **States far from resonance follow the others.** `far` are the far states, and `c k i` is the coupling of a near state `i` to a far one `k`, with the slope `c'` in time. The energy of the far states is `D` below the others, up to
`ν`. Further couplings `K` may take the far states anywhere, but only at the rate `b`, and they don't touch the states in the guess. `f` solves the equation of motion from a start in the near states. `y` is a guess for the near states with the same start, and solves the equation in which the far states are put in as `follow`, up to `r`. Then `f` stays near `y`. The rate `b` enters like a spread of the energies. -/
theorem elimination {far : ι → Prop} {c c' : ℝ → ι → ι → ℂ} {E : ι → ℝ} {D w w' ν R N N' s₀ s₁ : ℝ} (hD : 0 < D) (hs : s₀ ≤ s₁) (hc : ∀ s k i, c s k i ≠ 0 → far k ∧ ¬far i)
    (dc : ∀ s ∈ Icc s₀ s₁, ∀ k i, HasDerivAt (fun s => c s k i) (c' s k i) s) (bc : ∀ s ∈ Icc s₀ s₁, Band (c s) w) (bc' : ∀ s ∈ Icc s₀ s₁, Band (c' s) w') (w0 : 0 ≤ w) (w0' : 0 ≤ w') (ν0 : 0 ≤ ν)
    {K : ℝ → ι → ι → ℂ} {b : ℝ} (b0 : 0 ≤ b) (sK : ∀ s i j, conj (K s i j) = K s j i) (hK : ∀ s ∈ Ico s₀ s₁, ∀ x : ι → ℂ, (∀ k, (∀ i, c s k i = 0) → x k = 0) → ‖vec (through (K s) x)‖ ≤ b * ‖vec x‖)
    {f : ℝ → ι → ℂ} (cf : ContinuousOn f (Icc s₀ s₁)) (df : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt f (lightRate E (c s) s (f s) + through (K s) (f s)) (Ici s) s)
    {y y' r : ℝ → ι → ℂ} (cy : ContinuousOn y (Icc s₀ s₁)) (dy : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt y (y' s) (Ici s) s) (y0 : ∀ s i, far i → y s i = 0) (yK : ∀ s i j, K s i j * y s j = 0) (start : f s₀ = y s₀)
    (hy' : ∀ s ∈ Ico s₀ s₁, ∀ i, y' s i = twoSteps D E (c s) s (y s) i + r s i) (hr : ∀ s ∈ Ico s₀ s₁, ‖vec (r s)‖ ≤ R)
    (hν : ∀ s ∈ Icc s₀ s₁, ∀ k i, c s k i ≠ 0 → y s i ≠ 0 → |E k - E i + D| ≤ ν) (hN : ∀ s ∈ Icc s₀ s₁, ‖vec (y s)‖ ≤ N) (hN' : ∀ s ∈ Ico s₀ s₁, ‖vec (y' s)‖ ≤ N') :
    ‖vec (f s₁) - vec (y s₁)‖ ≤ 2 * (w / D * N) + (s₁ - s₀) * (R + ((w' + (ν + b) * w) * N + w * N') / D) := by
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN s₀ (left_mem_Icc.2 hs))
  have D1 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  have sm : ∀ s ∈ Icc s₀ s₁, ‖vec (follow D E (c s) s (y s))‖ ≤ w / D * N := fun s h => (norm_follow_le hD E (bc s h) s (y s)).trans (mul_le_mul_of_nonneg_left (hN s h) (by positivity))
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ι → ℂ, X = fun s => follow D E (c s) s (y s) := ⟨_, rfl⟩
  have X0 : ∀ s i, ¬far i → X s i = 0 := fun s i hi => by
    simp only [hX, follow]
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    by_cases h : c s i j = 0
    · simp [h]
    · exact absurd (hc s i j h).1 hi
  -- the guess with the far states solves the equation of motion up to a small rest
  have eq : ∀ s ∈ Ico s₀ s₁, ∀ i, lightRate E (c s) s (y s + X s) i = (y' s i - r s i) - Complex.I * ∑ j, c s i j * ph (s * (E i - E j)) * y s j := fun s h i => by
    have t : ∀ j, (c s i j + conj (c s j i)) * ph (s * (E i - E j)) * (y s + X s) j = conj (c s j i) * ph (s * (E i - E j)) * X s j + c s i j * ph (s * (E i - E j)) * y s j := fun j => by
      rw [Pi.add_apply]
      have a1 : c s i j * X s j = 0 := by
        by_cases h : c s i j = 0
        · rw [h, zero_mul]
        · rw [X0 s j (hc s i j h).2, mul_zero]
      have a2 : conj (c s j i) * y s j = 0 := by
        by_cases h : c s j i = 0
        · rw [h, map_zero, zero_mul]
        · rw [y0 s j (hc s j i h).1, mul_zero]
      linear_combination ph (s * (E i - E j)) * a1 + ph (s * (E i - E j)) * a2
    rw [lightRate, Finset.sum_congr rfl fun j _ => t j, Finset.sum_add_distrib, hy' s h i, twoSteps, hX]
    ring
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ι → ℂ, d = fun s => f s - (y s + X s) := ⟨_, rfl⟩
  have dX : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt X (fun k => lag D E (c s) (c' s) s (y s) (y' s) k - Complex.I * ∑ i, c s k i * ph (s * (E k - E i)) * y s i) (Ici s) s := fun s h => by
    rw [hX]; exact hasDerivWithinAt_follow hD.ne' E (dc s (Ico_subset_Icc_self h)) (dy s h)
  have cX : ContinuousOn X (Icc s₀ s₁) := by
    have cp : Continuous ph := by unfold ph; fun_prop
    rw [hX]
    refine continuousOn_pi.2 fun k => continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (continuousOn_pi.1 cy i))
    · exact fun s h => (dc s h k i).continuousAt.continuousWithinAt
    · exact (cp.comp (by fun_prop : Continuous fun s => s * (E k - E i))).continuousOn
  have dd : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt d ((lightRate E (c s) s (d s) + through (K s) (d s)) + -(r s + lag D E (c s) (c' s) s (y s) (y' s) - through (K s) (X s))) (Ici s) s := fun s h => by
    have z : through (K s) (y s) = 0 := by funext i; simp [through, yK]
    rw [hd]
    refine ((df s h).sub ((dy s h).add (dX s h))).congr_deriv ?_
    rw [lightRate_sub, through_sub, through_add, z, zero_add]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, eq s h i]
    ring
  -- how far the solution is from the guess
  have fin : ∀ s ∈ Icc s₀ s₁, ‖vec (X s)‖ ≤ w / D * N := by rw [hX]; exact sm
  have last : ‖vec (f s₁) - vec (y s₁)‖ ≤ ‖vec (d s₁)‖ + ‖vec (X s₁)‖ := by
    have e : vec (f s₁) - vec (y s₁) = vec (d s₁) + vec (X s₁) := by rw [hd]; ext i; simp; ring
    rw [e]; exact norm_add_le _ _
  have first : ‖vec (d s₀)‖ = ‖vec (X s₀)‖ := by
    have e : vec (d s₀) = -vec (X s₀) := by rw [hd]; ext i; simp [start]
    rw [e, norm_neg]
  have x0 := fin s₀ (left_mem_Icc.2 hs)
  have x1 := fin s₁ (right_mem_Icc.2 hs)
  rcases hs.eq_or_lt with rfl | hs'
  · rw [sub_self, zero_mul]; linarith
  have m : s₀ ∈ Ico s₀ s₁ := ⟨le_rfl, hs'⟩
  have R0 : 0 ≤ R := (norm_nonneg _).trans (hr s₀ m)
  have N0' : 0 ≤ N' := (norm_nonneg _).trans (hN' s₀ m)
  have toL : ∀ {g : ℝ → ι → ℂ} {g' : ι → ℂ} {s : ℝ}, HasDerivWithinAt g g' (Ici s) s → HasDerivWithinAt (fun s => vec (g s)) (vec g') (Ici s) s := fun h =>
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ h)
  have g := norm_le_of_turn_add (f := fun s => vec (d s)) (p := fun s => vec (lightRate E (c s) s (d s) + through (K s) (d s))) (e := fun s => vec (-(r s + lag D E (c s) (c' s) s (y s) (y' s) - through (K s) (X s)))) (c := R + ((w' + (ν + b) * w) * N + w * N') / D) hs
    ((PiLp.continuous_toLp 2 _).comp_continuousOn (by rw [hd]; exact cf.sub (cy.add cX))) (by positivity) (fun s h => toL (dd s h)) (fun s _ => by
      have e : vec (lightRate E (c s) s (d s) + through (K s) (d s)) = vec (lightRate E (c s) s (d s)) + vec (through (K s) (d s)) := by ext i; simp
      rw [e, inner_add_right, Complex.add_re, re_inner_lightRate, zero_add]
      exact re_inner_hermitian (sK s) (vec (d s))) fun s h => by
      have e : vec (-(r s + lag D E (c s) (c' s) s (y s) (y' s) - through (K s) (X s))) = -(vec (r s) + vec (lag D E (c s) (c' s) s (y s) (y' s)) - vec (through (K s) (X s))) := by ext i; simp
      have q : ‖vec (through (K s) (X s))‖ ≤ b * (w / D * N) := (hK s h (X s) fun k hk => by simp [hX, follow, hk]).trans (mul_le_mul_of_nonneg_left (fin s (Ico_subset_Icc_self h)) b0)
      rw [e, norm_neg, show R + ((w' + (ν + b) * w) * N + w * N') / D = R + ((w' + ν * w) * N + w * N') / D + b * (w / D * N) by field_simp; ring]
      refine (norm_sub_le _ _).trans (add_le_add ?_ q)
      refine (norm_add_le _ _).trans (add_le_add (hr s h) ((norm_lag_le hD (bc s (Ico_subset_Icc_self h)) (bc' s (Ico_subset_Icc_self h)) ν0 s (y' s) (hν s (Ico_subset_Icc_self h))).trans ?_))
      have h1 := hN s (Ico_subset_Icc_self h)
      have h2 := hN' s h
      gcongr
  linarith

end PhyslibColdAtoms.Scattering
