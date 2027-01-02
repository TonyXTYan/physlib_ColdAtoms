/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.BoxSum

/-!
# Sums over nonzero momentum transfers

## Overview

In a periodic cube each transfer is a multiple of the reciprocal spacing h.
The zero transfer leaves the incident pair in its original state and is omitted.
The probability can depend on the direction of the transfer and oscillate with
its length. For convergence we ask only that a decreasing radial function bounds
its absolute value and is integrable in space.

## Key results

* `summable_transfers` proves absolute convergence for each positive spacing.
* `tendsto_transfers` takes the limit as the spacing tends to zero for a
  continuous function, using the nearest lattice point at each position.
-/

namespace PhyslibColdAtoms.BoxSum

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι] {h : ℝ}

/-- Vector with integer coordinates n in units of h. -/
def point (h : ℝ) (n : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun d => h * n d)

/-- The contribution of a momentum transfer, excluding the incident mode. -/
def transfer (F : EuclideanSpace ℝ ι → ℝ) (h : ℝ) (n : ι → ℤ) : ℝ :=
  open Classical in if n = 0 then 0 else F (point h n)

variable {F : EuclideanSpace ℝ ι → ℝ} {g : ℝ → ℝ}

private lemma transfer_le (hb : ∀ x, ‖F x‖ ≤ g ‖x‖) (hh : 0 < h) (n : ι → ℤ) :
    ‖transfer F h n‖ ≤ term g h n := by
  by_cases hn : n = 0
  · simp [transfer, hn, term_zero]
  rw [transfer, ite_eq_right hn, term_of_ne hn]
  have he : ‖point h n‖ = h * lenInt n := by
    change len (h • (fun d => (n d : ℝ))) = _
    rw [len_smul, abs_of_pos hh, lenInt]
  exact (hb _).trans_eq (congrArg g he)

omit [Fintype ι] in
private lemma point_tendsto (x : ι → ℝ) :
    Tendsto (fun h : ℝ => point h (cell (h⁻¹ • x))) (𝓝[>] 0) (𝓝 (WithLp.toLp 2 x)) := by
  have hlim : Tendsto (fun h : ℝ => h * (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_mul] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0)).mul_const (1 / 2 : ℝ)
  refine ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).tendsto x).comp
    (f := fun h : ℝ => fun d => h * (cell (h⁻¹ • x) d : ℝ)) (tendsto_pi_nhds.mpr fun d => ?_)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [Real.norm_eq_abs, abs_sub_comm]
  calc
    _ = |h * (h⁻¹ * x d - (round (h⁻¹ * x d) : ℝ))| := by
      rw [mul_sub, mul_inv_cancel_left₀ hh.ne']
      rfl
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (abs_sub_round _) hh.le

variable [Nonempty ι]

/-- Any angular dependence is allowed under the same integrable radial bound. -/
theorem summable_transfers (hb : ∀ x, ‖F x‖ ≤ g ‖x‖) (hg : ∀ r, 0 < r → 0 ≤ g r)
    (hd : AntitoneOn g (Ioi 0)) (hi : Integrable fun x : EuclideanSpace ℝ ι => g ‖x‖)
    (hh : 0 < h) : Summable (transfer F h) :=
  (summable_box hg hd hi hh).of_norm_bounded (transfer_le hb hh)

/-- **From momentum transfers to an integral.** The function may oscillate.
Only the radial bound is required to decrease. -/
theorem tendsto_transfers (hc : Continuous F) (hb : ∀ x, ‖F x‖ ≤ g ‖x‖)
    (hg : ∀ r, 0 < r → 0 ≤ g r) (hd : AntitoneOn g (Ioi 0))
    (hi : Integrable fun x : EuclideanSpace ℝ ι => g ‖x‖) :
    Tendsto (fun h : ℝ => h ^ Fintype.card ι * ∑' n, transfer F h n) (𝓝[>] 0)
      (𝓝 (∫ x, F x)) := by
  let step (h : ℝ) (x : ι → ℝ) := transfer F h (cell (h⁻¹ • x))
  have hC : (1 + halfDiag ι)⁻¹ ≠ 0 := (inv_pos.mpr one_add_halfDiag_pos).ne'
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  refine (tendsto_integral_filter_of_dominated_convergence (F := step) _
    ?_ ?_ ((integrable_len hi).comp_smul hC) ?_).congr' ?_
  · exact Eventually.of_forall fun h =>
      ((show Measurable (transfer F h) from Measurable.of_discrete).comp
        (measurable_cell.comp (measurable_const_smul h⁻¹))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [ae_ne_zero] with x hx
    exact (transfer_le hb hh _).trans (term_cell_le hg hd hh hx)
  · filter_upwards [ae_ne_zero] with x hx
    have hl := point_tendsto x
    have hn : WithLp.toLp 2 x ≠ 0 := by simpa using hx
    refine ((hc.tendsto _).comp hl).congr' ?_
    filter_upwards [hl.eventually (isOpen_ne.mem_nhds hn)] with h hh
    have ne : cell (h⁻¹ • x) ≠ 0 := by
      intro hz
      exact hh (by simp [hz, point]; rfl)
    exact (ite_eq_right ne).symm
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have hs := summable_transfers hb hg hd hi hh
    have he : (∫ x : ι → ℝ, transfer F h (cell x)) = ∑' n, transfer F h n := by
      rw [← integral_map measurable_cell.aemeasurable
        (show Measurable (transfer F h) from Measurable.of_discrete).aestronglyMeasurable,
        measurePreserving_cell.map_eq, integral_countable (integrable_count_iff.2 hs.norm)]
      simp [Measure.real]
    have eq := Measure.integral_comp_smul (volume : Measure (ι → ℝ))
      (fun x => transfer F h (cell x)) h⁻¹
    rw [he, Module.finrank_pi, inv_pow, inv_inv, abs_of_pos (pow_pos hh _), smul_eq_mul] at eq
    exact eq

end
end PhyslibColdAtoms.BoxSum
