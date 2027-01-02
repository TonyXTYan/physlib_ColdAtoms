/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.MovingRecoil

/-!
# Stopping the recoil clock and bounding its mean

## Overview

Before the m-th photon the atom may stay within a narrow range of
speeds where the rate is well controlled. Stop the count at m to use
that local rate cap. A second use of the same stopping operation gives
the expected count in terms of the crossing probabilities. The proof
only differentiates finite sums of these probabilities.

## Key results

* `JumpLaw.stop` sets the rate to zero after the threshold is reached.
* `JumpLaw.before` bounds the probability of reaching a count using
  the rate cap only below that count.
* `JumpLaw.mean_bounds` bounds the mean number of completed cycles from
  integrated rates on the full ensemble and on low-count paths.

## Hypotheses

The probability space, nondecreasing paths and intensity are inputs.
The forward equation states that the flow into level k+1 is the
integral of the intensity on level k. It specifies count marginals,
without specifying a conditional law for the entire sequence of waits.
-/

namespace PhyslibColdAtoms.Doppler.Recoil

open MeasureTheory Set
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Forward equation for a counting process with a possibly fluctuating
scattering intensity r. Time and intensity must be in reciprocal units. -/
structure JumpLaw (P : Measure Ω) (N : ℝ → Ω → ℕ) (r : ℝ → Ω → ℝ) (T : ℝ) : Prop where
  /-- No completed cycles initially. -/
  start : ∀ ω, N 0 ω = 0
  /-- The path records a cumulative count. -/
  increasing : ∀ ω, MonotoneOn (fun t => N t ω) (Icc 0 T)
  /-- The count can be observed at any time. -/
  measurable : ∀ t ∈ Icc 0 T, Measurable (N t)
  /-- The probability of having reached a positive count has no atom in time. -/
  continuous : ∀ k, ContinuousOn (countTail P N (k + 1)) (Icc 0 T)
  /-- Scattering rates are nonnegative. -/
  nonneg : ∀ t ∈ Ioo 0 T, ∀ ω, 0 ≤ r t ω
  /-- The ensemble has finite mean rate. -/
  integrable : ∀ t ∈ Ioo 0 T, Integrable (r t) P
  /-- Probability crosses each level at the total rate on that level. -/
  forward : ∀ k t, t ∈ Ioo 0 T → HasDerivAt (countTail P N (k + 1))
    (∫ ω in {ω | N t ω = k}, r t ω ∂P) t

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ → Ω → ℕ} {r : ℝ → Ω → ℝ} {Λ T t : ℝ}

omit [IsProbabilityMeasure P] in
/-- Stop at m. All previous rates and all crossing probabilities up
to m inclusive are unchanged. -/
theorem JumpLaw.stop (h : JumpLaw P N r T) (m : ℕ) :
    JumpLaw P (fun s ω => min (N s ω) m) (fun s => {ω | N s ω < m}.indicator (r s)) T := by
  have he (k : ℕ) : countTail P (fun s ω => min (N s ω) m) (k + 1) =
      if k < m then countTail P N (k + 1) else fun _ => 0 := by
    ext s
    by_cases hk : k < m <;> simp [countTail, hk, le_min_iff]
  have hm (s : ℝ) (hs : s ∈ Ioo 0 T) : MeasurableSet {ω | N s ω < m} :=
    measurableSet_lt (h.measurable s (Ioo_subset_Icc_self hs)) measurable_const
  refine ⟨fun ω => by simp [h.start], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω a ha b hb hab
    exact min_le_min_right m (h.increasing ω ha hb hab)
  · exact fun s hs => (h.measurable s hs).min measurable_const
  · intro k
    rw [he]
    split
    · exact h.continuous k
    · exact continuousOn_const
  · exact fun s hs => indicator_nonneg (fun ω _ => h.nonneg s hs ω)
  · exact fun s hs => (h.integrable s hs).indicator (hm _ hs)
  · intro k s hs
    rw [he, setIntegral_indicator (hm s hs)]
    split
    next hk =>
      rw [show {ω | min (N s ω) m = k} ∩ {ω | N s ω < m} = {ω | N s ω = k} by
        ext ω; change min (N s ω) m = k ∧ N s ω < m ↔ N s ω = k; omega]
      exact h.forward k s hs
    next hk =>
      rw [show {ω | min (N s ω) m = k} ∩ {ω | N s ω < m} = ∅ by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω
        change ¬(min (N s ω) m = k ∧ N s ω < m)
        rintro ⟨he, hl⟩
        rw [min_eq_left hl.le] at he
        exact hk (he ▸ hl), setIntegral_empty]
      exact hasDerivAt_const s _

/-- The stopped clock satisfies the crossing inequality with any
nonnegative rate cap valid strictly below the stopping level. -/
theorem JumpLaw.stop_flux (h : JumpLaw P N r T)
    {m : ℕ} (hΛ : 0 ≤ Λ)
    (hr : ∀ s ∈ Ioo 0 T, ∀ ω, N s ω < m → r s ω ≤ Λ) :
    BoundedFlux (countTail P (fun s ω => min (N s ω) m)) Λ T := by
  have h' := h.stop m
  refine flux_of_intensity h'.start (fun s hs => h'.measurable s (Ioo_subset_Icc_self hs))
    h'.continuous h'.integrable ?_ h'.forward
  intro s hs
  refine ae_of_all _ (fun ω => ?_)
  by_cases hk : N s ω < m
  · exact (indicator_of_mem hk (r s)).le.trans (hr s hs ω hk)
  · simpa only [indicator_of_notMem (show ω ∉ {ω | N s ω < m} from hk)] using hΛ

/-- A rate bound valid until the m-th jump suffices to bound the chance
of reaching m. Later jumps may be arbitrarily fast. -/
theorem JumpLaw.before (h : JumpLaw P N r T)
    {m : ℕ} (hΛ : 0 ≤ Λ)
    (hr : ∀ s ∈ Ioo 0 T, ∀ ω, N s ω < m → r s ω ≤ Λ) (ht : t ∈ Icc 0 T) :
    countTail P N m t ≤ poissonTail m (Λ * t) := by
  have hb := h.stop_flux hΛ hr
  simpa only [countTail, le_min_iff, le_refl, and_true] using hb.le_poisson hΛ m ht

omit [IsProbabilityMeasure P] in
private theorem sum_deriv (h : JumpLaw P N r T) (m : ℕ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∑ k ∈ Finset.range m, countTail P N (k + 1) s)
      (∫ ω in {ω | N t ω < m}, r t ω ∂P) t := by
  induction m with
  | zero => simpa using hasDerivAt_const t (0 : ℝ)
  | succ m ih =>
    have hd : Disjoint {ω | N t ω < m} {ω | N t ω = m} :=
      Set.disjoint_left.mpr (fun _ hlt he => (ne_of_lt hlt) he)
    have hm : MeasurableSet {ω | N t ω = m} :=
      measurableSet_eq_fun (h.measurable t (Ioo_subset_Icc_self ht)) measurable_const
    rw [show {ω | N t ω < m + 1} = {ω | N t ω < m} ∪ {ω | N t ω = m} by
      ext ω; change N t ω < m + 1 ↔ N t ω < m ∨ N t ω = m; omega,
      setIntegral_union hd hm (h.integrable t ht).integrableOn
        (h.integrable t ht).integrableOn]
    simpa only [Finset.sum_range_succ] using ih.fun_add (h.forward m t ht)

private theorem mean_eq (h : JumpLaw P N r T) (hT : 0 ≤ T)
    (hs : Summable (fun k => countTail P N (k + 1) T)) :
    HasSum (fun k => countTail P N (k + 1) T) (∫ ω, (N T ω : ℝ) ∂P) := by
  let X := fun k : ℕ => {ω | k + 1 ≤ N T ω}.indicator (fun _ => (1 : ℝ))
  have hm (k : ℕ) : MeasurableSet {ω | k + 1 ≤ N T ω} :=
    measurableSet_le measurable_const (h.measurable T ⟨hT, le_rfl⟩)
  have hi (k : ℕ) : Integrable (X k) P := (integrable_const _).indicator (hm k)
  have he (k : ℕ) : (∫ ω, X k ω ∂P) = countTail P N (k + 1) T := by
    unfold X
    rw [integral_indicator_const 1 (hm k), smul_eq_mul, mul_one]
    rfl
  have hn : Summable fun k => ∫ ω, ‖X k ω‖ ∂P := by
    refine hs.congr (fun k => ?_)
    rw [← he]
    exact integral_congr_ae (ae_of_all _ (fun ω => (Real.norm_of_nonneg
      (indicator_nonneg (s := {ω | k + 1 ≤ N T ω}) (f := fun _ => (1 : ℝ))
        (by intros; norm_num) ω)).symm))
  have hx (ω : Ω) : ∑' k, X k ω = (N T ω : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range (N T ω))]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun k hk =>
        indicator_of_mem (show ω ∈ {ω | k + 1 ≤ N T ω} from Finset.mem_range.mp hk) _)]
      simp
    · intro k hk
      exact indicator_of_notMem
        (show ω ∉ {ω | k + 1 ≤ N T ω} from fun h => hk (Finset.mem_range.mpr h)) _
  simpa only [he, hx] using hasSum_integral_of_summable_integral_norm hi hn

/-- A lower bound on the ensemble rate below level m and an upper
bound B′ across all paths give bounds on the expected count in terms
of the primitive B starting at zero. No interchange of an infinite
sum with a derivative is needed. -/
theorem JumpLaw.mean_envelope (h : JumpLaw P N r T) (hT : 0 ≤ T) {m : ℕ} {a : ℝ} {B : ℝ → ℝ}
    (ha : ∀ s ∈ Ioo 0 T, a ≤ ∫ ω in {ω | N s ω < m}, r s ω ∂P)
    (hcB : ContinuousOn B (Icc 0 T)) (hB : B 0 = 0)
    (hb : ∀ s ∈ Ioo 0 T, ∃ b, HasDerivAt B b s ∧ (∫ ω, r s ω ∂P) ≤ b) :
    a * T ≤ (∫ ω, (N T ω : ℝ) ∂P) ∧ (∫ ω, (N T ω : ℝ) ∂P) ≤ B T := by
  let f := fun n : ℕ => fun s => ∑ k ∈ Finset.range n, countTail P N (k + 1) s
  have hc (n : ℕ) : ContinuousOn (f n) (Icc 0 T) :=
    continuousOn_finsetSum _ (fun i _ => h.continuous i)
  have hd (n : ℕ) : DifferentiableOn ℝ (f n) (interior (Icc 0 T)) := by
    rw [interior_Icc]
    exact fun _ ht => (sum_deriv h n ht).differentiableAt.differentiableWithinAt
  have h0 (n : ℕ) : f n 0 = 0 := by simp [f, countTail, h.start]
  have hi : 0 ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hj : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hl : a * T ≤ f m T := by
    have hh : ∀ s ∈ interior (Icc 0 T), a ≤ deriv (f m) s := by
      rw [interior_Icc]
      intro s hs
      unfold f
      rw [(sum_deriv h m hs).deriv]
      exact ha s hs
    simpa only [h0, sub_zero] using
      (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv (hc _) (hd _) hh 0 hi T hj hT
  have hu (n : ℕ) : f n T ≤ B T := by
    rw [← sub_nonpos]
    refine flux_comparison (f := fun s => f n s - B s) (Λ := 0) ((hc _).sub hcB)
      (by simp [h0, hB]) ?_ hj
    intro s hs
    obtain ⟨b, d, hrate⟩ := hb s hs
    refine ⟨_, (sum_deriv h n hs).fun_sub d, ?_⟩
    rw [neg_zero, zero_mul, sub_nonpos]
    exact (setIntegral_le_integral (h.integrable s hs) (ae_of_all _ (h.nonneg s hs))).trans hrate
  have hp (k : ℕ) : 0 ≤ countTail P N (k + 1) T := measureReal_nonneg
  have he := mean_eq h hT (summable_of_sum_range_le hp hu)
  exact ⟨hl.trans (sum_le_hasSum (Finset.range m) (fun k _ => hp k) he),
    le_of_tendsto he.tendsto_sum_nat (Filter.Eventually.of_forall hu)⟩

/-- Constant upper and lower bounds on the ensemble rate give
corresponding linear bounds on the expected count. -/
theorem JumpLaw.mean_bounds (h : JumpLaw P N r T) (hT : 0 ≤ T) {m : ℕ} {a b : ℝ}
    (ha : ∀ s ∈ Ioo 0 T, a ≤ ∫ ω in {ω | N s ω < m}, r s ω ∂P)
    (hb : ∀ s ∈ Ioo 0 T, (∫ ω, r s ω ∂P) ≤ b) :
    a * T ≤ (∫ ω, (N T ω : ℝ) ∂P) ∧ (∫ ω, (N T ω : ℝ) ∂P) ≤ b * T := by
  refine h.mean_envelope (B := fun s => b * s) hT ha (by fun_prop) (by simp) ?_
  intro s hs
  exact ⟨b, by simpa using (hasDerivAt_id' s).const_mul b, hb s hs⟩

end
end PhyslibColdAtoms.Doppler.Recoil
