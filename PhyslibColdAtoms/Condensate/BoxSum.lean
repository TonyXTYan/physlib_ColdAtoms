/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From a sum over the momenta of a box to an integral

## Overview

In a periodic box the wave vectors are the points `h n`, `n ∈ ℤᵈ`, with `h = 2π/ℓ` for sides `ℓ`.
"Replace the sum by an integral" means `hᵈ ∑_{n ≠ 0} f(h‖n‖) → ∫ f(‖x‖) dᵈx` as `h → 0`. This file
proves it for every decreasing `f ≥ 0` whose integral over space is finite. The function may be
infinite at the origin, as the momentum distribution of a condensate is; the point `n = 0` is left
out.

The proof: the sum is the integral of the function that takes, at `x`, the value of `f` at the nearest
point of the lattice. That function is at most `f(‖x‖/C)` with a `C` that depends only on `d`, so the
limit may be taken inside the integral.

## Key results

* `measurePreserving_cell` : every integer point is the nearest one for a set of volume one.
* `summable_box`, `tendsto_box` : the sum is finite, and its limit is the integral.
-/

namespace PhyslibColdAtoms.BoxSum

open MeasureTheory Filter Topology Set

variable {ι : Type*} [Fintype ι]

/-- The Euclidean length of a list of coordinates. -/
noncomputable def len (x : ι → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖

/-- The Euclidean length of an integer point. -/
noncomputable def lenInt (n : ι → ℤ) : ℝ := len fun i => (n i : ℝ)

/-- The integer point nearest to `x`. -/
noncomputable def cell (x : ι → ℝ) (i : ι) : ℤ := round (x i)

theorem len_nonneg (x : ι → ℝ) : 0 ≤ len x := norm_nonneg _

theorem len_smul (r : ℝ) (x : ι → ℝ) : len (r • x) = |r| * len x := by
  rw [len, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, len]

theorem len_eq_zero {x : ι → ℝ} : len x = 0 ↔ x = 0 := by
  rw [len, norm_eq_zero, WithLp.toLp_eq_zero]

theorem continuous_len : Continuous (len : (ι → ℝ) → ℝ) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

theorem abs_le_len (x : ι → ℝ) (i : ι) : |x i| ≤ len x :=
  PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ ι) i

theorem one_le_lenInt {n : ι → ℤ} (hn : n ≠ 0) : 1 ≤ lenInt n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  refine le_trans ?_ (abs_le_len _ i)
  exact_mod_cast Int.one_le_abs hi

theorem lenInt_neg (n : ι → ℤ) : lenInt (-n) = lenInt n := by
  have : (fun i => (((-n) i : ℤ) : ℝ)) = (-1 : ℝ) • fun i => (n i : ℝ) := by ext i; simp
  rw [lenInt, this, len_smul]; simp [lenInt]

theorem lenInt_eq_zero {n : ι → ℤ} : lenInt n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    linarith [one_le_lenInt hn]
  · rintro rfl
    exact len_eq_zero.2 (by ext; simp)

/-- Half the diagonal of a cell. -/
noncomputable def halfDiag (ι : Type*) [Fintype ι] : ℝ := len fun _ : ι => (1 / 2 : ℝ)

theorem one_add_halfDiag_pos : 0 < 1 + halfDiag ι :=
  add_pos_of_pos_of_nonneg one_pos (len_nonneg _)

theorem abs_len_sub_cell (x : ι → ℝ) : |lenInt (cell x) - len x| ≤ halfDiag ι := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← WithLp.toLp_sub, halfDiag, len, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h := abs_sub_round (x i)
  rw [abs_sub_comm] at h
  simpa [cell] using h

omit [Fintype ι] in
theorem measurable_cell : Measurable (cell : (ι → ℝ) → ι → ℤ) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : (fun x : ι → ℝ => cell x i) = fun x => ⌊x i + 1 / 2⌋ := by ext x; simp [cell, round_eq]
  rw [h]
  exact Measurable.floor ((measurable_pi_apply (X := fun _ : ι => ℝ) i).add_const (1 / 2 : ℝ))

/-- Every integer point is the nearest one for a cube of volume one. -/
theorem measurePreserving_cell :
    MeasurePreserving (cell : (ι → ℝ) → ι → ℤ) volume Measure.count := by
  refine ⟨measurable_cell, Measure.ext_of_singleton fun n => ?_⟩
  rw [Measure.map_apply measurable_cell (measurableSet_singleton _), Measure.count_singleton]
  have h : (cell : (ι → ℝ) → ι → ℤ) ⁻¹' {n} =
      Set.pi univ fun i => Ico ((n i : ℝ) - 1 / 2) (n i + 1 / 2) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, funext_iff, cell, round_eq, Int.floor_eq_iff, Set.mem_pi,
      Set.mem_univ, true_implies, mem_Ico]
    refine forall_congr' fun i => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]
  rw [h, Real.volume_pi_Ico]
  norm_num

section Limit

variable {f : ℝ → ℝ}

/-- The terms of the sum: `f(h‖n‖)`, without the point `n = 0`. -/
noncomputable def term (f : ℝ → ℝ) (h : ℝ) (n : ι → ℤ) : ℝ :=
  open Classical in if n = 0 then 0 else f (h * lenInt n)

theorem term_zero (f : ℝ → ℝ) (h : ℝ) : term f h (0 : ι → ℤ) = 0 := by rw [term, ite_eq_left rfl]

theorem term_of_ne {n : ι → ℤ} (hn : n ≠ 0) (f : ℝ → ℝ) (h : ℝ) : term f h n = f (h * lenInt n) := by
  rw [term, ite_eq_right hn]

theorem term_nonneg (h0 : ∀ r, 0 < r → 0 ≤ f r) {h : ℝ} (hh : 0 < h) (n : ι → ℤ) : 0 ≤ term f h n := by
  by_cases hn : n = 0
  · rw [hn, term_zero]
  · rw [term_of_ne hn]
    exact h0 _ (mul_pos hh (one_pos.trans_le (one_le_lenInt hn)))

/-- `f` at the nearest point of the lattice is at most `f(‖x‖/C)`, `C = 1 + ` half the diagonal. -/
theorem term_cell_le (h0 : ∀ r, 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Ioi 0)) {h : ℝ} (hh : 0 < h)
    {x : ι → ℝ} (hx : x ≠ 0) :
    term f h (cell (h⁻¹ • x)) ≤ f (len ((1 + halfDiag ι)⁻¹ • x)) := by
  have hD : 0 ≤ halfDiag ι := len_nonneg _
  have hx' : 0 < len x := (len_nonneg x).lt_of_ne fun h => hx (len_eq_zero.1 h.symm)
  have hl : len ((1 + halfDiag ι)⁻¹ • x) = len x / (1 + halfDiag ι) := by
    rw [len_smul, abs_of_pos (by positivity)]; field_simp
  have hp : 0 < len x / (1 + halfDiag ι) := by positivity
  rw [hl]
  by_cases hn : cell (h⁻¹ • x) = 0
  · rw [hn, term_zero]; exact h0 _ hp
  have h1 := one_le_lenInt hn
  rw [term_of_ne hn]
  refine hf hp (mul_pos hh (one_pos.trans_le h1)) ?_
  have h2 := (abs_le.1 (abs_len_sub_cell (h⁻¹ • x))).1
  rw [len_smul, abs_of_pos (inv_pos.2 hh)] at h2
  have h3 : h⁻¹ * len x ≤ lenInt (cell (h⁻¹ • x)) * (1 + halfDiag ι) := by nlinarith
  refine (div_le_iff₀ (by positivity : 0 < 1 + halfDiag ι)).2 ?_
  calc len x = h * (h⁻¹ * len x) := by field_simp
    _ ≤ h * (lenInt (cell (h⁻¹ • x)) * (1 + halfDiag ι)) := mul_le_mul_of_nonneg_left h3 hh.le
    _ = _ := by ring

theorem integrable_len (hint : Integrable fun x : EuclideanSpace ℝ ι => f ‖x‖) :
    Integrable fun x : ι → ℝ => f (len x) :=
  (PiLp.volume_preserving_toLp ι).integrable_comp_of_integrable hint

theorem measurable_term (f : ℝ → ℝ) (h : ℝ) : Measurable (term f h : (ι → ℤ) → ℝ) :=
  Measurable.of_discrete

theorem measurable_step (f : ℝ → ℝ) (h : ℝ) :
    Measurable fun x : ι → ℝ => term f h (cell (h⁻¹ • x)) := by
  have h1 : Measurable fun x : ι → ℝ => h⁻¹ • x := measurable_const_smul h⁻¹
  exact (measurable_term f h).comp (measurable_cell.comp h1)

variable [Nonempty ι]

theorem ae_ne_zero : ∀ᵐ x : ι → ℝ, x ≠ 0 := by
  have := Measure.ae_ne (volume : Measure (ι → ℝ)) 0
  exact this

theorem integrable_term (h0 : ∀ r, 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Ioi 0))
    (hint : Integrable fun x : EuclideanSpace ℝ ι => f ‖x‖) {h : ℝ} (hh : 0 < h) :
    Integrable fun x : ι → ℝ => term f h (cell (h⁻¹ • x)) := by
  have hC : (1 + halfDiag ι)⁻¹ ≠ 0 := (inv_pos.2 one_add_halfDiag_pos).ne'
  refine ((integrable_len hint).comp_smul hC).mono' ?_ ?_
  · exact (measurable_step f h).aestronglyMeasurable
  · filter_upwards [ae_ne_zero] with x hx
    rw [Real.norm_of_nonneg (term_nonneg h0 hh _)]
    exact term_cell_le h0 hf hh hx

/-- The sum over the lattice is finite. -/
theorem summable_box (h0 : ∀ r, 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Ioi 0))
    (hint : Integrable fun x : EuclideanSpace ℝ ι => f ‖x‖) {h : ℝ} (hh : 0 < h) :
    Summable (term f h : (ι → ℤ) → ℝ) := by
  have h1 : Integrable fun x : ι → ℝ => term f h (cell (h⁻¹ • h • x)) :=
    Integrable.comp_smul (f := fun x : ι → ℝ => term f h (cell (h⁻¹ • x)))
      (integrable_term h0 hf hint hh) hh.ne'
  have h2 : Integrable (term f h ∘ cell) (volume : Measure (ι → ℝ)) := by
    refine h1.congr (Eventually.of_forall fun x => ?_)
    show term f h (cell (h⁻¹ • h • x)) = term f h (cell x)
    rw [inv_smul_smul₀ hh.ne']
  have h3 := (measurePreserving_cell.integrable_comp (measurable_term f h).aestronglyMeasurable).1 h2
  exact (integrable_count_iff.1 h3).of_norm

/-- The sum is the integral of a step function. -/
theorem box_eq_integral (h0 : ∀ r, 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Ioi 0))
    (hint : Integrable fun x : EuclideanSpace ℝ ι => f ‖x‖) {h : ℝ} (hh : 0 < h) :
    h ^ Fintype.card ι * ∑' n : ι → ℤ, term f h n = ∫ x : ι → ℝ, term f h (cell (h⁻¹ • x)) := by
  have h1 : ∑' n : ι → ℤ, term f h n = ∫ y : ι → ℝ, term f h (cell y) := by
    have h2 : ∫ n : ι → ℤ, term f h n ∂Measure.count = ∑' n : ι → ℤ, term f h n := by
      rw [integral_countable (integrable_count_iff.2 (summable_box h0 hf hint hh).norm)]
      refine tsum_congr fun n => ?_
      rw [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    rw [← h2, ← measurePreserving_cell.map_eq]
    exact integral_map measurable_cell.aemeasurable (measurable_term f h).aestronglyMeasurable
  have h4 := Measure.integral_comp_smul (volume : Measure (ι → ℝ))
    (fun y => term f h (cell y)) h⁻¹
  rw [h4, h1, Module.finrank_pi, inv_pow, inv_inv, abs_of_pos (pow_pos hh _), smul_eq_mul]

/-- **From the sum over a box to an integral.** For a decreasing `f ≥ 0` that is continuous on
`(0, ∞)` and has a finite integral over space, `hᵈ ∑_{n ≠ 0} f(h‖n‖) → ∫ f(‖x‖) dᵈx` as `h → 0`. -/
theorem tendsto_box (h0 : ∀ r, 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Ioi 0))
    (hc : ContinuousOn f (Ioi 0)) (hint : Integrable fun x : EuclideanSpace ℝ ι => f ‖x‖) :
    Tendsto (fun h : ℝ => h ^ Fintype.card ι * ∑' n : ι → ℤ, term f h n) (𝓝[>] 0)
      (𝓝 (∫ x : EuclideanSpace ℝ ι, f ‖x‖)) := by
  have hC : (1 + halfDiag ι)⁻¹ ≠ 0 := (inv_pos.2 one_add_halfDiag_pos).ne'
  have e : ∫ x : EuclideanSpace ℝ ι, f ‖x‖ = ∫ x : ι → ℝ, f (len x) :=
    ((PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding _).symm
  rw [e]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun h x => term f h (cell (h⁻¹ • x))) _ ?_ ?_ ((integrable_len hint).comp_smul hC) ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (integrable_term h0 hf hint hh).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [ae_ne_zero] with x hx
    rw [Real.norm_of_nonneg (term_nonneg h0 hh _)]
    exact term_cell_le h0 hf hh hx
  · filter_upwards [ae_ne_zero] with x hx
    have hx' : 0 < len x := (len_nonneg x).lt_of_ne fun h => hx (len_eq_zero.1 h.symm)
    have hbound : ∀ h : ℝ, 0 < h → |h * lenInt (cell (h⁻¹ • x)) - len x| ≤ h * halfDiag ι := by
      intro h hh
      have h1 := abs_len_sub_cell (h⁻¹ • x)
      rw [len_smul, abs_of_pos (inv_pos.2 hh)] at h1
      calc _ = |h * (lenInt (cell (h⁻¹ • x)) - h⁻¹ * len x)| := by congr 1; field_simp
        _ = h * |lenInt (cell (h⁻¹ • x)) - h⁻¹ * len x| := by rw [abs_mul, abs_of_pos hh]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hh.le
    have hlim0 : Tendsto (fun h : ℝ => h * halfDiag ι) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ => h * halfDiag ι) (𝓝 0) (𝓝 (0 * halfDiag ι)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun h : ℝ => h * lenInt (cell (h⁻¹ • x))) (𝓝[>] 0) (𝓝 (len x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim0
      filter_upwards [self_mem_nhdsWithin] with h hh using hbound h hh
    refine ((hc.continuousAt (Ioi_mem_nhds hx')).tendsto.comp hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hlim0.eventually_lt_const hx'] with h hh hlt
    have hn : cell (h⁻¹ • x) ≠ 0 := fun hn => by
      have h1 := hbound h hh
      rw [hn, lenInt_eq_zero.2 rfl, mul_zero, zero_sub, abs_neg, abs_of_pos hx'] at h1
      exact absurd h1 (not_le.2 hlt)
    rw [term_of_ne hn]; rfl
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (box_eq_integral h0 hf hint hh).symm

end Limit

end PhyslibColdAtoms.BoxSum
