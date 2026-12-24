/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import PhyslibColdAtoms.Condensate.ManyAtoms

/-!
# Interactions of positive type

## Overview

A pair interaction `w` is of *positive type* if `∑ᵢⱼ cᵢcⱼ w(xᵢ - xⱼ) ≥ 0` for any points `xᵢ` and real
numbers `cᵢ`. This says that no arrangement of positive and negative charges, interacting through `w`
with self-energies included, has a negative energy. A `w` whose Fourier transform is not negative is
of this kind.

For such a `w` the energy of `n` atoms can be compared with that of a smooth cloud: put the `n` atoms
as positive charges into a negative cloud `P`. That the total is not negative is a lower bound for
the energy of the atoms by an energy *linear* in where they are (`nonneg_against`). This is what the
mean-field limit needs.

## Key results

* `IsPositiveType.abs_le` : `|w(x)| ≤ w(0)`.
* `IsPositiveType.nonneg_against` : `0 ≤ ∑ᵢⱼ w(xᵢ - xⱼ) - 2c ∑ᵢ ∫ w(xᵢ - y) dP(y) + c² ∬ w dP dP`, for any
  probability distribution `P`. The cloud is reached by drawing `K → ∞` independent points from `P`,
  so nothing is asked of `w` but that it is measurable.
* `isPositiveType_cosTransform` : `w(x) = ∫ g(k) cos(k·x) dk` with `g ≥ 0` is of positive type.
* `cosTransform_eq_sub` : with `g` of any sign, `w` is a difference of two interactions of positive
  type.
* `isPositiveType_gaussian` : `e^{-a|x|²}` is of positive type.
-/

namespace PhyslibColdAtoms.ManyAtoms

open MeasureTheory Filter Topology Finset

/-! ## A. Averages over independent samples -/

section Sampling

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {K : ℕ}

/-- Two different samples are distributed as `P ⊗ P`. -/
theorem map_sample_pair {k l : Fin K} (h : k ≠ l) :
    (Measure.pi fun _ : Fin K => P).map (fun Y => (Y k, Y l)) = P.prod P := by
  have h3 := (ProbabilityTheory.iIndepFun_pi (ι := Fin K) (X := fun _ => id)
    (μ := fun _ : Fin K => P) fun _ => aemeasurable_id).indepFun h
  have h4 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply k).aemeasurable (measurable_pi_apply l).aemeasurable).1 h3
  refine h4.trans ?_
  have h5 := (measurePreserving_eval (fun _ : Fin K => P) k).map_eq
  have h6 := (measurePreserving_eval (fun _ : Fin K => P) l).map_eq
  exact congrArg₂ Measure.prod h5 h6

theorem integral_sample_pair {F : E × E → ℝ} (hF : Measurable F) {k l : Fin K} (h : k ≠ l) :
    ∫ Y, F (Y k, Y l) ∂(Measure.pi fun _ : Fin K => P) = ∫ z, F z ∂(P.prod P) := by
  rw [← map_sample_pair (P := P) h, integral_map (by fun_prop) hF.aestronglyMeasurable]

theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

/-- The average of a double sum over `K` samples. The diagonal is counted apart. -/
theorem integral_sample_sum {F : E × E → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    ∫ Y, ∑ k, ∑ l, F (Y k, Y l) ∂(Measure.pi fun _ : Fin K => P) =
      K * (K - 1) * ∫ z, F z ∂(P.prod P) + K * ∫ y, F (y, y) ∂P := by
  have hi : ∀ k l : Fin K, Integrable (fun Y : Fin K → E => F (Y k, Y l))
      (Measure.pi fun _ : Fin K => P) := fun k l =>
    integrable_of_bdd (hF.comp (by fun_prop)) fun Y => hC _
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  have h1 : ∀ k : Fin K, ∫ Y, ∑ l, F (Y k, Y l) ∂(Measure.pi fun _ : Fin K => P) =
      (K - 1) * ∫ z, F z ∂(P.prod P) + ∫ y, F (y, y) ∂P := fun k => by
    rw [integral_finsetSum _ fun l _ => hi k l, ← sum_erase_add _ _ (mem_univ k),
      sum_congr rfl fun l hl => integral_sample_pair hF (ne_of_mem_erase hl).symm, sum_const,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_comp_eval (μ := fun _ : Fin K => P) (f := fun y => F (y, y))
        (hF.comp (by fun_prop)).aestronglyMeasurable, Nat.cast_pred k.pos]
  simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- What holds up to `b / K` for every number `K` of samples holds exactly. -/
theorem nonneg_of_forall_sample {a b : ℝ} (h : ∀ K : ℕ, 0 < K → 0 ≤ a + b / K) : 0 ≤ a := by
  have h1 : Tendsto (fun K : ℕ => a + b / K) atTop (𝓝 (a + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat b).const_add a
  rw [add_zero] at h1
  exact ge_of_tendsto h1 (eventually_atTop.2 ⟨1, fun K hK => h K hK⟩)

end Sampling

/-! ## B. Positive type -/

variable {d : ℕ}

/-- An even interaction for which no arrangement of charges has a negative energy. -/
structure IsPositiveType (w : Pos d → ℝ) : Prop where
  even : ∀ x, w (-x) = w x
  sum_nonneg : ∀ (n : ℕ) (x : Fin n → Pos d) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * w (x i - x j)

namespace IsPositiveType

variable {w w' : Pos d → ℝ}

theorem sum_nonneg' (hw : IsPositiveType w) {ι : Type*} [Fintype ι] (x : ι → Pos d) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * w (x i - x j) := by
  have h := hw.sum_nonneg _ (x ∘ (Fintype.equivFin ι).symm) (c ∘ (Fintype.equivFin ι).symm)
  rw [← Equiv.sum_comp (Fintype.equivFin ι).symm]
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [← Equiv.sum_comp (Fintype.equivFin ι).symm]
  rfl

theorem abs_le (hw : IsPositiveType w) (x : Pos d) : |w x| ≤ w 0 := by
  have h1 := hw.sum_nonneg 2 ![x, 0] ![1, 1]
  have h2 := hw.sum_nonneg 2 ![x, 0] ![1, -1]
  have h3 := hw.even x
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_zero,
    zero_sub, h3] at h1 h2
  rw [_root_.abs_le]
  constructor <;> linarith

theorem zero_nonneg (hw : IsPositiveType w) : 0 ≤ w 0 := (abs_nonneg _).trans (hw.abs_le 0)

theorem symm (hw : IsPositiveType w) (x y : Pos d) : w (x - y) = w (y - x) := by
  rw [← hw.even, neg_sub]

theorem zero : IsPositiveType (fun _ : Pos d => (0 : ℝ)) := ⟨fun _ => rfl, fun n x c => by simp⟩

theorem add (hw : IsPositiveType w) (hw' : IsPositiveType w') :
    IsPositiveType fun x => w x + w' x := by
  refine ⟨fun x => by rw [hw.even, hw'.even], fun n x c => ?_⟩
  simp only [mul_add, sum_add_distrib]
  exact add_nonneg (hw.sum_nonneg n x c) (hw'.sum_nonneg n x c)

theorem const_mul (hw : IsPositiveType w) {a : ℝ} (ha : 0 ≤ a) : IsPositiveType fun x => a * w x := by
  refine ⟨fun x => by rw [hw.even], fun n x c => ?_⟩
  have h := mul_nonneg ha (hw.sum_nonneg n x c)
  simp only [mul_sum] at h
  refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

/-- **Atoms in a cloud of opposite charge.** For any probability distribution `P` and any charge `c`
of the cloud, the energy of `n` atoms is at least `2c ∑ᵢ ∫ w(xᵢ - y) dP(y) - c² ∬ w dP dP`, with the
self-energy `w(0)` of each atom included. -/
theorem nonneg_against (hw : IsPositiveType w) (hm : Measurable w) (P : Measure (Pos d))
    [IsProbabilityMeasure P] {n : ℕ} (x : Fin n → Pos d) (c : ℝ) :
    0 ≤ ∑ i, ∑ j, w (x i - x j) - 2 * c * ∑ i, ∫ y, w (x i - y) ∂P +
      c ^ 2 * ∫ z, w (z.1 - z.2) ∂(P.prod P) := by
  set D := ∫ z, w (z.1 - z.2) ∂(P.prod P)
  refine nonneg_of_forall_sample (b := c ^ 2 * (w 0 - D)) fun K hK => ?_
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  -- the atoms and `K` samples of charge `-c/K`
  have h1 : ∀ Y : Fin K → Pos d, 0 ≤ ∑ i, ∑ j, w (x i - x j) -
      2 * (c / K) * ∑ k, ∑ i, w (x i - Y k) + (c / K) ^ 2 * ∑ k, ∑ l, w (Y k - Y l) := fun Y => by
    have h := hw.sum_nonneg' (Sum.elim x Y) (Sum.elim (fun _ => 1) fun _ => -(c / K))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib] at h
    refine h.trans_eq ?_
    have e1 : ∑ i, ∑ k, 1 * -(c / K) * w (x i - Y k) = -(c / K) * ∑ k, ∑ i, w (x i - Y k) := by
      rw [sum_comm]; simp only [mul_sum, one_mul]
    have e2 : ∑ k, ∑ i, -(c / K) * 1 * w (Y k - x i) = -(c / K) * ∑ k, ∑ i, w (x i - Y k) := by
      simp only [mul_sum, mul_one, hw.symm (Y _)]
    have e3 : ∑ k, ∑ l, -(c / K) * -(c / K) * w (Y k - Y l) =
        (c / K) ^ 2 * ∑ k, ∑ l, w (Y k - Y l) := by
      simp only [mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    rw [e1, e2, e3]
    simp only [one_mul]
    ring
  have h2 := integral_nonneg (μ := Measure.pi fun _ : Fin K => P) h1
  have i1 : ∀ (k : Fin K) (i : Fin n), Integrable (fun Y : Fin K → Pos d => w (x i - Y k))
      (Measure.pi fun _ : Fin K => P) := fun k i =>
    integrable_of_bdd (hm.comp (by fun_prop)) fun Y => hw.abs_le _
  have i2 : ∀ k l : Fin K, Integrable (fun Y : Fin K → Pos d => w (Y k - Y l))
      (Measure.pi fun _ : Fin K => P) := fun k l =>
    integrable_of_bdd (hm.comp (by fun_prop)) fun Y => hw.abs_le _
  have j1 := (integrable_finsetSum univ fun k _ => integrable_finsetSum univ fun i _ =>
    i1 k i).const_mul (2 * (c / K))
  have j2 := (integrable_finsetSum univ fun k _ => integrable_finsetSum univ fun l _ =>
    i2 k l).const_mul ((c / K) ^ 2)
  have j3 : Integrable (fun Y : Fin K → Pos d => ∑ i, ∑ j, w (x i - x j) -
      2 * (c / K) * ∑ k, ∑ i, w (x i - Y k)) (Measure.pi fun _ : Fin K => P) :=
    (integrable_const _).sub j1
  rw [integral_add j3 j2, integral_sub (integrable_const _) j1,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => integrable_finsetSum univ fun i _ => i1 k i] at h2
  have e1 : ∀ k : Fin K, ∫ Y, ∑ i, w (x i - Y k) ∂(Measure.pi fun _ : Fin K => P) =
      ∑ i, ∫ y, w (x i - y) ∂P := fun k => by
    rw [integral_finsetSum _ fun i _ => i1 k i]
    exact sum_congr rfl fun i _ => integral_comp_eval (μ := fun _ : Fin K => P)
      (f := fun y => w (x i - y)) (hm.comp (by fun_prop)).aestronglyMeasurable
  have e2 := integral_sample_sum (P := P) (K := K) (F := fun z => w (z.1 - z.2))
    (hm.comp measurable_sub) fun z => hw.abs_le _
  simp only [sub_self, integral_const, probReal_univ, one_smul] at e2
  rw [e2] at h2
  simp only [e1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  refine h2.trans_eq ?_
  field_simp
  ring

/-- The energy of a cloud is not negative. -/
theorem integral_nonneg_self (hw : IsPositiveType w) (hm : Measurable w) (P : Measure (Pos d))
    [IsProbabilityMeasure P] : 0 ≤ ∫ z, w (z.1 - z.2) ∂(P.prod P) := by
  simpa using hw.nonneg_against hm P (n := 0) Fin.elim0 1

end IsPositiveType

/-! ## C. Examples -/

theorem isPositiveType_cos (k : Pos d) : IsPositiveType fun x => Real.cos (∑ a, k a * x a) := by
  refine ⟨fun x => ?_, fun n x c => ?_⟩
  · simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, Real.cos_neg]
  · have h : ∑ i, ∑ j, c i * c j * Real.cos (∑ a, k a * (x i - x j) a) =
        (∑ i, c i * Real.cos (∑ a, k a * x i a)) ^ 2 +
          (∑ i, c i * Real.sin (∑ a, k a * x i a)) ^ 2 := by
      simp only [sq, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [show ∑ a, k a * (x i - x j) a = ∑ a, k a * x i a - ∑ a, k a * x j a by
        simp only [Pi.sub_apply, mul_sub, sum_sub_distrib], Real.cos_sub]
      ring
    rw [h]
    positivity

/-- The interaction `w(x) = ∫ g(k) cos(k·x) dk` with the Fourier transform `g`. -/
noncomputable def cosTransform (g : Pos d → ℝ) (x : Pos d) : ℝ :=
  ∫ k, g k * Real.cos (∑ a, k a * x a)

theorem integrable_cosTransform {g : Pos d → ℝ} (hg : Integrable g) (x : Pos d) :
    Integrable fun k => g k * Real.cos (∑ a, k a * x a) :=
  hg.mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun k => Real.abs_cos_le_one _)

theorem measurable_cosTransform {g : Pos d → ℝ} (hg : Integrable g) :
    Measurable (cosTransform g) := by
  have h : Continuous (cosTransform g) := by
    refine continuous_of_dominated (bound := fun k => ‖g k‖)
      (fun x => (integrable_cosTransform hg x).aestronglyMeasurable) (fun x => ?_) hg.norm ?_
    · refine Eventually.of_forall fun k => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    · exact Eventually.of_forall fun k => by fun_prop
  exact h.measurable

/-- **A Fourier transform that is not negative gives an interaction of positive type.** -/
theorem isPositiveType_cosTransform {g : Pos d → ℝ} (hg : Integrable g) (h0 : ∀ k, 0 ≤ g k) :
    IsPositiveType (cosTransform g) := by
  refine ⟨fun x => ?_, fun n x c => ?_⟩
  · exact integral_congr_ae (Eventually.of_forall fun k => by
      simp only [(isPositiveType_cos k).even x])
  · have h : ∑ i, ∑ j, c i * c j * cosTransform g (x i - x j) =
        ∫ k, g k * ∑ i, ∑ j, c i * c j * Real.cos (∑ a, k a * (x i - x j) a) := by
      simp only [cosTransform, ← integral_const_mul]
      rw [← sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
        (integrable_cosTransform hg (x i - x j)).const_mul (c i * c j),
        ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (integrable_cosTransform hg (x i - x j)).const_mul (c i * c j)]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [h]
    exact integral_nonneg fun k => mul_nonneg (h0 k) ((isPositiveType_cos k).sum_nonneg n x c)

/-- An interaction with any integrable Fourier transform is a difference of two of positive type. -/
theorem cosTransform_eq_sub {g : Pos d → ℝ} (hg : Integrable g) (x : Pos d) :
    cosTransform g x = cosTransform (fun k => max (g k) 0) x - cosTransform (fun k => max (-g k) 0) x := by
  rw [cosTransform, cosTransform, cosTransform,
    ← integral_sub (integrable_cosTransform hg.pos_part x) (integrable_cosTransform hg.neg_part x)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only
  rw [← sub_mul]
  congr 1
  rcases le_total 0 (g k) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- The Fourier transform of a Gaussian, as an integral over `cos(k·x)`. -/
theorem cosTransform_gaussian {b : ℝ} (hb : 0 < b) (x : Pos d) :
    cosTransform (fun k => Real.exp (-b * ∑ a, k a ^ 2)) x =
      (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-(∑ a, x a ^ 2) / (4 * b)) := by
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have h := GaussianFourier.integral_cexp_neg_mul_sum_add hb' fun a => Complex.I * (x a : ℂ)
  have hi := GaussianFourier.integrable_cexp_neg_mul_sum_add hb' fun a => Complex.I * (x a : ℂ)
  have e1 : ∀ k : Pos d, (Complex.exp (-(b : ℂ) * ∑ a, (k a : ℂ) ^ 2 +
      ∑ a, Complex.I * (x a : ℂ) * k a)).re =
        Real.exp (-b * ∑ a, k a ^ 2) * Real.cos (∑ a, k a * x a) := fun k => by
    have e2 : -(b : ℂ) * ∑ a, (k a : ℂ) ^ 2 + ∑ a, Complex.I * (x a : ℂ) * k a =
        ((-b * ∑ a, k a ^ 2 : ℝ) : ℂ) + ((∑ a, k a * x a : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [sum_mul]
      congr 1
      exact sum_congr rfl fun a _ => by ring
    rw [e2]
    generalize -b * ∑ a, k a ^ 2 = A
    generalize ∑ a, k a * x a = B
    rw [Complex.exp_re]
    simp
  have e3 : ((Real.pi : ℂ) / b) ^ ((Fintype.card (Fin d) : ℂ) / 2) *
      Complex.exp ((∑ a, (Complex.I * (x a : ℂ)) ^ 2) / (4 * b)) =
        (((Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-(∑ a, x a ^ 2) / (4 * b)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    simp only [mul_pow, Complex.I_sq, neg_one_mul, sum_neg_distrib, Fintype.card_fin]
    push_cast
    rfl
  rw [cosTransform, ← integral_congr_ae (Eventually.of_forall e1)]
  have h2 := integral_re hi
  simp only [RCLike.re_eq_complex_re] at h2
  rw [h2, h, e3, Complex.ofReal_re]

/-- **A Gaussian repulsion is of positive type.** -/
theorem isPositiveType_gaussian {a : ℝ} (ha : 0 < a) :
    IsPositiveType fun x : Pos d => Real.exp (-a * ∑ i, x i ^ 2) := by
  have hb : 0 < 1 / (4 * a) := by positivity
  have hi : Integrable fun k : Pos d => Real.exp (-(1 / (4 * a)) * ∑ i, k i ^ 2) := by
    have h : ∀ k : Pos d, Real.exp (-(1 / (4 * a)) * ∑ i, k i ^ 2) =
        ∏ i, Real.exp (-(1 / (4 * a)) * k i ^ 2) := fun k => by rw [mul_sum, Real.exp_sum]
    simp only [h]
    exact Integrable.fintype_prod (f := fun _ y => Real.exp (-(1 / (4 * a)) * y ^ 2))
      fun _ => integrable_exp_neg_mul_sq hb
  have h1 := isPositiveType_cosTransform hi fun k => (Real.exp_pos _).le
  have h2 : 0 < (Real.pi / (1 / (4 * a))) ^ ((d : ℝ) / 2) := by positivity
  have h3 := h1.const_mul (inv_nonneg.2 h2.le)
  have e : (fun x : Pos d => ((Real.pi / (1 / (4 * a))) ^ ((d : ℝ) / 2))⁻¹ *
      cosTransform (fun k => Real.exp (-(1 / (4 * a)) * ∑ i, k i ^ 2)) x) =
        fun x => Real.exp (-a * ∑ i, x i ^ 2) := by
    ext x
    rw [cosTransform_gaussian hb, inv_mul_cancel_left₀ h2.ne']
    congr 1
    field_simp
  rwa [e] at h3

end PhyslibColdAtoms.ManyAtoms
