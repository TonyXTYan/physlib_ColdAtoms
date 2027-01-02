/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShortRun
import PhyslibColdAtoms.Scattering.FlightsInFlow

/-!
# Time continuity of the recorded cells

## Overview

The collision flow is continuous in L² outside the core and vanishes inside it.
Plancherel transfers this continuity to measured momenta. A detector cell uses
two momentum amplitudes a fixed kick apart. Along a sufficiently fast subsequence
their squared norms have an integrable majorant. This lets us pass to the limit
without assuming pointwise continuity of any L² representative.

## Key results

* `LongTail.continuous_measuredFlight` gives continuity in L² for the measured wave.
* `KickSelection.continuous_mixedTable` gives continuity of each source-averaged cell.
* `StripDesign.continuous_strip_table` specialises to fixed physical strips.

## Hypotheses

The pulse settings, input and source distribution stay fixed as flight time varies.
The allowed source shifts give a normalised table almost surely, including missed
detections. No density or regularity of the distribution of flight times is needed.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology ENNReal

namespace LongTail

variable {L : LongTail} {R D c : ℝ} (hR : L.core < R)
  (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)

private lemma continuous_flight_time (g : SquareIntegrable) :
    Continuous fun t => flight hR hD hc t g := by
  let W := {x : Space3 | L.core < ‖x‖}
  let P := LpToLpRestrictCLM Space3 ℂ ℂ (volume : Measure Space3) 2 W
  have h : Continuous fun t => P (flight hR hD hc t g) :=
    (isMeanFlight_flight hR hD hc g).continuous
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (h.tendsto t)).congr fun u => ?_
  let f := flight hR hD hc u g - flight hR hD hc t g
  have he : W.indicator (f : Space3 → ℂ) =ᵐ[volume] f := by
    filter_upwards [flight_core hR hD hc u g, flight_core hR hD hc t g,
      Lp.coeFn_sub (flight hR hD hc u g) (flight hR hD hc t g)] with x hu ht hx
    by_cases hW : x ∈ W
    · exact indicator_of_mem hW _
    · rw [indicator_of_notMem hW]
      have hle : ‖x‖ ≤ L.core := not_lt.mp hW
      simp only [f, hx, Pi.sub_apply, hu hle, ht hle, sub_self]
  rw [← map_sub]
  change ‖P f‖ = ‖f‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ W f),
    ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_beyond L.core).nullMeasurableSet,
    eLpNorm_congr_ae he]

/-- The momentum amplitudes depend continuously on the duration of the flight in L². -/
theorem continuous_measuredFlight (g : SquareIntegrable) :
    Continuous fun t => measuredFlight hR hD hc t g := by
  have hπ := Real.pi_pos
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h := ((tendsto_iff_norm_sub_tendsto_zero.mp
    ((continuous_flight_time hR hD hc g).tendsto t)).pow 2).const_mul (((2 * Real.pi) ^ 3)⁻¹)
  rw [zero_pow two_ne_zero, mul_zero] at h
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun s => ?_
  let u := flight hR hD hc s g
  let v := flight hR hD hc t g
  have hu := memLp_momenta (Lp.memLp u)
  have hv := memLp_momenta (Lp.memLp v)
  refine (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr ?_
  change ((2 * Real.pi) ^ 3)⁻¹ * ‖u - v‖ ^ 2 = ‖hu.toLp _ - hv.toLp _‖ ^ 2
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity), norm_sq_eq_integral, norm_sq_eq_integral]
  have hd : ∫ x, ‖(u - v : SquareIntegrable) x‖ ^ 2 = ∫ x, ‖((u : Space3 → ℂ) - v) x‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [Lp.coeFn_sub u v] with x hx; rw [hx])
  rw [hd, ← integral_norm_sq_momenta ((Lp.memLp u).sub (Lp.memLp v))]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [momenta_sub (Lp.memLp u) (Lp.memLp v), Lp.coeFn_sub (hu.toLp _) (hv.toLp _),
    hu.coeFn_toLp, hv.coeFn_toLp] with K hk hsub a b
  rw [hsub, Pi.sub_apply, a, b, ← hk]
  rfl

end LongTail

namespace KickSelection

/-- Along a fast subsequence, summing the squared errors gives a pointwise
majorant of finite integral and almost everywhere convergence. -/
private lemma dominated_subsequence {x : SquareIntegrable} {z : ℕ → SquareIntegrable}
    (hz : Tendsto z atTop (𝓝 x)) :
    ∃ (φ : ℕ → ℕ) (B : Space3 → ℝ), Integrable B ∧ ∀ᵐ k : Space3,
      Tendsto (fun n => z (φ n) k) atTop (𝓝 (x k)) ∧ ∀ n, ‖z (φ n) k‖ ^ 2 ≤ B k := by
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp hz).pow 2
  rw [zero_pow two_ne_zero] at h
  obtain ⟨φ, -, hφ⟩ := extraction_forall_of_eventually
    (fun n : ℕ => h.eventually (ge_mem_nhds (show (0 : ℝ) < (1 / 2) ^ n by positivity)))
  let E (n : ℕ) (k : Space3) := ‖z (φ n) k - x k‖ ^ 2
  have hi (n : ℕ) : Integrable (E n) := by
    have he : MemLp (fun k => z (φ n) k - x k) 2 := (Lp.memLp (z (φ n))).sub (Lp.memLp x)
    exact he.integrable_norm_pow (p := 2) two_ne_zero
  have hm (n : ℕ) : AEMeasurable (fun k => ENNReal.ofReal (E n k)) volume :=
    (hi n).aemeasurable.ennreal_ofReal
  let A (k : Space3) := ∑' n, ENNReal.ofReal (E n k)
  have ha : AEMeasurable A volume := AEMeasurable.tsum hm
  have hf : (∫⁻ k, A k) ≠ ⊤ := by
    unfold A
    rw [lintegral_tsum hm]
    have h1 (n : ℕ) : (∫⁻ k, ENNReal.ofReal (E n k)) = ENNReal.ofReal (‖z (φ n) - x‖ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => sq_nonneg _),
        norm_sq_eq_integral]
      congr 1
      exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub (z (φ n)) x] with k hk; rw [hk]; rfl)
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _)
      (summable_geometric_two.of_nonneg_of_le (fun n => sq_nonneg _) hφ)]
    exact ENNReal.ofReal_ne_top
  have hx : Integrable fun k => ‖x k‖ ^ 2 := (Lp.memLp x).integrable_norm_pow (p := 2) two_ne_zero
  have hB := (hx.add (integrable_toReal_of_lintegral_ne_top ha hf)).const_mul (2 : ℝ)
  refine ⟨φ, _, hB, ?_⟩
  filter_upwards [ae_lt_top' ha hf] with k hk
  have he (n : ℕ) : (ENNReal.ofReal (E n k)).toReal = E n k :=
    ENNReal.toReal_ofReal (sq_nonneg _)
  constructor
  · have hs := (ENNReal.summable_toReal (f := fun n => ENNReal.ofReal (E n k)) hk.ne).tendsto_atTop_zero
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [he] at hs
    simpa only [E, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt
  · intro n
    have he' : E n k ≤ (A k).toReal := (he n).symm.le.trans (ENNReal.toReal_mono hk.ne
      (le_tsum (fun n => ENNReal.ofReal (E n k)) n))
    have hn := norm_le_norm_add_norm_sub (x k) (z (φ n) k)
    rw [norm_sub_rev] at hn
    change _ ≤ 2 * (‖x k‖ ^ 2 + (A k).toReal)
    unfold E at he'
    linarith only [he', pow_le_pow_left₀ (norm_nonneg _) hn 2,
      sq_nonneg (‖x k‖ - ‖z (φ n) k - x k‖)]

/-- The contribution of a fixed set of relative labels is continuous whenever
each local weight is continuous and dominated by the two incident intensities. -/
private lemma continuous_detector (W : Set Space3) (F : Space3 → ℂ → ℂ → ℝ)
    (hm : ∀ x : SquareIntegrable, IntegrableOn (fun k => F k (x k) (x (k + kickQ))) W)
    (hc : ∀ k, Continuous fun z : ℂ × ℂ => F k z.1 z.2)
    (hb : ∀ k z w, ‖F k z w‖ ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2) :
    Continuous fun x : SquareIntegrable => ∫ k in W, F k (x k) (x (k + kickQ)) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_of_subseq_tendsto fun z hz => ?_
  obtain ⟨φ, B, hi, h⟩ := dominated_subsequence hz
  have hq := measurePreserving_add_right (volume : Measure Space3) kickQ
  have h' := hq.quasiMeasurePreserving.ae h
  refine ⟨φ, tendsto_integral_of_dominated_convergence (fun k => B k + B (k + kickQ))
    (fun n => (hm (z (φ n))).aestronglyMeasurable)
    (hi.add (hq.integrable_comp_of_integrable hi)).integrableOn ?_ ?_⟩
  · intro n
    refine ae_restrict_of_ae ?_
    filter_upwards [h, h'] with k hk hk'
    exact (hb k _ _).trans (add_le_add (hk.2 n) (hk'.2 n))
  · refine ae_restrict_of_ae ?_
    filter_upwards [h, h'] with k hk hk'
    exact ((hc k).tendsto _).comp (hk.1.prodMk_nhds hk'.1)

private lemma norm_cell_le {T : Click → Click → ℝ} {m : ℝ}
    (h : (∀ i j, 0 ≤ T i j) ∧ ∑ i, ∑ j, T i j = m) (i j : Click) :
    ‖T i j‖ ≤ m := by
  rw [Real.norm_of_nonneg (h.1 i j), ← h.2]
  exact (Finset.single_le_sum (f := T i) (fun j _ => h.1 i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h.1 i j) (Finset.mem_univ i))

variable {α β : ℝ}

private lemma continuous_kickClicks (p : CertifiedPulse α) (q : CertifiedPulse β) (i j : Click) :
    Continuous fun z : ℂ × ℂ => kickClicks p q z.1 z.2 i j := by
  have ht : Continuous fun z : ℂ × ℂ => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 :=
    (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)
  have hs {γ : ℝ} (r : CertifiedPulse γ) :
      Continuous fun z : ℂ × ℂ => BraggPair.singleScore r z.1 z.2 :=
    ht.sub (continuous_const.mul (((continuous_fst.mul continuous_const).norm.pow 2).add
      ((continuous_snd.mul continuous_const).norm.pow 2)))
  have hj : Continuous fun z : ℂ × ℂ => BraggPair.jointScore p q z.1 z.2 :=
    (((hs p).add (hs q)).sub ht).add (continuous_const.mul
      ((((continuous_fst.mul continuous_const).mul continuous_const).add
        ((continuous_snd.mul continuous_const).mul continuous_const)).norm.pow 2))
  have ho (u v : Fin 2) : Continuous fun z : ℂ × ℂ => BraggPair.outcome p q z.1 z.2 u v := by
    simp only [BraggPair.outcome]
    split_ifs
    · exact ((ht.add (hs p)).add ((hs q).add hj)).div_const _
    · exact ((ht.add (hs p)).sub ((hs q).add hj)).div_const _
    · exact ((ht.sub (hs p)).add ((hs q).sub hj)).div_const _
    · exact ((ht.sub (hs p)).sub ((hs q).sub hj)).div_const _
  cases i <;> cases j <;> simp only [kickClicks, lossyProb]
  · exact continuous_const.mul (continuous_finsetSum Finset.univ fun u _ =>
      continuous_finsetSum Finset.univ fun v _ => ho u v)
  · rename_i v
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun u _ => ho u v)
  · rename_i u
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun v _ => ho u v)
  · exact continuous_const.mul (ho _ _)

variable (S : KickSelection) (s : Space3) (a : KickSetting α) (b : KickSetting β)

private lemma continuous_block (W : Set Space3) (i j : Click) :
    Continuous fun x => S.block s W a b x i j :=
  continuous_detector W (fun k z w => kickClicks (S.pulse a (k + s)) (S.pulse b (k + -s)) z w i j)
    (fun x => S.integrable_block s W a b x i j) (fun _ => continuous_kickClicks _ _ i j)
    (fun _ _ _ => norm_cell_le (kickClicks_law _ _ _ _) i j)

private lemma continuous_single (i : Click) : Continuous fun x => S.single s a x i :=
  continuous_finsetSum _ fun j _ => S.continuous_block s a (.nominal 0) _ i j

private lemma continuous_unseen : Continuous fun x => S.unseen s x :=
  continuous_detector _ (fun _ z _ => ‖z‖ ^ 2)
    (fun x => ((Lp.memLp x).integrable_norm_pow (p := 2) two_ne_zero).integrableOn)
    (fun _ => by fun_prop) (fun _ z w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _))

/-- Fixed detector settings and a fixed source give continuous cell probabilities
along every continuous path of nonzero relative states. -/
theorem continuous_mixedTable {x : ℝ → SquareIntegrable} (hx : Continuous x)
    (hn : ∀ t, 0 < ‖x t‖ ^ 2) (ν : Measure Space3) [IsProbabilityMeasure ν]
    (ho : ∀ᵐ s ∂ν, S.Overlap s) (i j : Click) :
    Continuous fun t => S.mixedTable (x t) a b ν i j := by
  refine continuous_of_dominated (fun t => (S.measurable_boostTable (x t) a b i j).aestronglyMeasurable)
    (bound := fun _ => 1) ?_ (integrable_const _) (ae_of_all _ fun s => ?_)
  · intro t
    exact ho.mono fun s hs => norm_cell_le (S.boost_law s (x t) a b hs (hn t)) i j
  · have cond (P : Prop) [Decidable P] {f : ℝ → ℝ} (hf : Continuous f) :
        Continuous fun t => if P then f t else 0 := by
      by_cases hp : P
      · simpa only [ite_eq_left hp] using hf
      · simp only [ite_eq_right hp]
        exact continuous_const
    exact (((((S.continuous_block s a b (S.joint s) i j).comp hx).add
      (cond (j = none) ((S.continuous_single s a i).comp hx))).add
      (cond (i = none) ((S.continuous_single (-s) b j).comp hx))).add
      (cond (i = none ∧ j = none) ((S.continuous_unseen s).comp hx))).div
      (hx.norm.pow 2) (fun t => (hn t).ne')

end KickSelection

namespace StripDesign

/-- Every recorded cell, including the double miss, is continuous in flight time
for a fixed physical strip design and a fixed admissible source. -/
theorem continuous_strip_table (D : StripDesign) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) {α β : ℝ}
    (p : KickSetting α) (q : KickSetting β) (ν : Measure Space3) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ s ∂ν, D.Allowed s) (i j : Click) :
    Continuous fun t : ℝ => D.selection.mixedTable (sphereMeasurement t g) p q ν i j := by
  let S := hardSphere 1 (by norm_num)
  have hc : Continuous fun t => sphereMeasurement t g :=
    LongTail.continuous_measuredFlight S.core_lt_ofShortRange S.tail_ofShortRange
      (by norm_num : (0 : ℝ) < 1) g
  refine D.selection.continuous_mixedTable p q hc (fun t => ?_) ν
    (hs.mono fun _ h => D.overlap h) i j
  have hn : ‖sphereMeasurement t g‖ = ‖g‖ :=
    LongTail.norm_measuredFlight S.core_lt_ofShortRange S.tail_ofShortRange
      (by norm_num : (0 : ℝ) < 1) t g
  rw [hn]
  exact pow_pos (by linarith [shellInput_lower, norm_le_norm_add_norm_sub g shellInput]) _

end StripDesign

end PhyslibColdAtoms.Scattering
