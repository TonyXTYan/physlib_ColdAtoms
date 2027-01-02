/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.CoolingRun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A count law with a different rate after each kick

## Overview

For a deterministic sequence of shifts, the scattering rate after n
kicks is a number aₙ. Integrating the forward equation one level at a
time gives the chance of reaching each count. These probabilities are
ordered in the level and increase in time. A single uniform variable
then realises all the count marginals on nondecreasing paths.

## Key results

* `crossing_deriv` solves the forward equation for each count level.
* `profile_law` realises it as an ensemble satisfying the jump law.
* `cooling_profile` supplies a cooling run for each deterministic
  sequence of shifts with the required initial value and step bound.
* `aligned_profile` realises the threshold of 76 kicks for aligned recoil.
* `unit_rate_witness` attains the general exit bound when every kick
  is maximal and the intensity is one per lifetime.

## Hypotheses

The rates are nonnegative and uniformly bounded. The uniform variable
couples the marginals to verify the hypotheses used for the bounds.
This construction makes no claim about the conditional law of the
waiting times or the directions of actual spontaneous emissions.
-/

namespace PhyslibColdAtoms.Doppler.Recoil

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

/-- Crossing probabilities obtained by an integrating factor at each
level. The sequence a gives the rate at each completed count. -/
def crossing (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun t => Real.exp (-(a n * t)) *
      ∫ s in (0 : ℝ)..t, Real.exp (a n * s) * a n * crossing a n s

variable {a : ℕ → ℝ} {Λ t x : ℝ}

private theorem crossing_zero (a : ℕ → ℝ) (n : ℕ) : crossing a (n + 1) 0 = 0 := by
  simp [crossing]

private theorem integrand_cont (n : ℕ) (hc : Continuous (crossing a n)) :
    Continuous (fun s => Real.exp (a n * s) * a n * crossing a n s) := by
  fun_prop

/-- All crossing probabilities vary continuously with time. -/
theorem crossing_cont (a : ℕ → ℝ) (n : ℕ) : Continuous (crossing a n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [crossing]
    exact Continuous.mul (by fun_prop)
      (intervalIntegral.continuous_primitive (integrand_cont n ih).intervalIntegrable 0)

/-- The rate on level n times the mass there gives the flux into n+1. -/
theorem crossing_deriv (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (crossing a (n + 1)) (a n * (crossing a n t - crossing a (n + 1) t)) t := by
  have hc := integrand_cont n (crossing_cont a n)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [crossing]
  refine (((hasDerivAt_id' t).const_mul (a n)).fun_neg.exp.fun_mul hd).congr_deriv ?_
  simp only [Real.exp_neg]
  have hp := (Real.exp_pos (a n * t)).ne'
  field_simp
  ring

private theorem crossing_order (ha : ∀ n, 0 ≤ a n) (ht : 0 ≤ t) (n : ℕ) :
    crossing a (n + 1) t ≤ crossing a n t := by
  induction n generalizing t with
  | zero =>
    rw [← sub_nonpos]
    refine flux_comparison (f := fun s => crossing a 1 s - 1) (Λ := a 0)
      ((crossing_cont _ _).continuousOn.sub continuousOn_const) ?_ ?_
      (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
    · simp [crossing_zero]
    · intro s _
      refine ⟨_, (crossing_deriv a 0 s).sub_const 1, ?_⟩
      rw [show crossing a 0 s = 1 from rfl]
      exact le_of_eq (by ring)
  | succ n ih =>
    rw [← sub_nonpos]
    refine flux_comparison (f := fun s => crossing a (n + 2) s - crossing a (n + 1) s)
      (Λ := a (n + 1)) ((crossing_cont _ _).continuousOn.sub (crossing_cont _ _).continuousOn)
      ?_ ?_ (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
    · simp [crossing_zero]
    · intro s hs
      refine ⟨_, (crossing_deriv a (n + 1) s).fun_sub (crossing_deriv a n s), ?_⟩
      linarith [mul_le_mul_of_nonneg_left (ih hs.1.le) (ha n)]

private theorem crossing_time (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    MonotoneOn (crossing a n) (Ici 0) := by
  cases n with
  | zero => exact monotoneOn_const
  | succ n =>
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (crossing_cont a _).continuousOn
    · exact fun s _ => (crossing_deriv a n s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(crossing_deriv a n s).deriv]
      exact mul_nonneg (ha n) (sub_nonneg.mpr (crossing_order ha (interior_subset hs) n))

private theorem crossing_nonneg (ha : ∀ n, 0 ≤ a n) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ crossing a (n + 1) t := by
  simpa only [crossing_zero] using crossing_time ha (n + 1)
    (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr ht) ht

/-- Every uniformly bounded nonnegative rate profile gives bounded
crossing fluxes for any horizon. -/
theorem crossing_flux (ha : ∀ n, 0 ≤ a n ∧ a n ≤ Λ) (T : ℝ) :
    BoundedFlux (crossing a) Λ T where
  base _ _ := le_rfl
  start n := (crossing_zero a n).le
  continuous _ := (crossing_cont a _).continuousOn
  flow n s hs := ⟨_, crossing_deriv a n s, mul_le_mul_of_nonneg_right (ha n).2
    (sub_nonneg.mpr (crossing_order (fun i => (ha i).1) hs.1.le n))⟩

private theorem crossing_small (ha : ∀ n, 0 ≤ a n ∧ a n ≤ Λ) (ht : 0 ≤ t) (hx : 0 < x) :
    ∃ n, crossing a (n + 1) t < x := by
  have hΛ := (ha 0).1.trans (ha 0).2
  have h : HasSum (fun j : ℕ => Real.exp (-(Λ * t)) * (Λ * t) ^ j / j.factorial) 1 :=
    hasSum_one_poissonMeasure (⟨Λ * t, mul_nonneg hΛ ht⟩ : ℝ≥0)
  obtain ⟨n, hn⟩ := (h.tendsto_sum_nat.eventually_const_lt (show 1 - x < 1 by linarith)).exists
  refine ⟨n, lt_of_le_of_lt ((crossing_order (fun i => (ha i).1) ht n).trans
    ((crossing_flux ha t).le_poisson hΛ n ⟨ht, le_rfl⟩)) ?_⟩
  rw [poissonTail, Finset.mul_sum]
  simp only [← mul_div_assoc]
  exact sub_lt_comm.mp hn

/-- Coupling of the count marginals by a common uniform variable x.
The first crossing probability below x identifies the count. -/
def profileCount (a : ℕ → ℝ) (t x : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, crossing a (n + 1) t < x then Nat.find h else 0

private theorem profile_iff (ha : ∀ n, 0 ≤ a n ∧ a n ≤ Λ) (ht : 0 ≤ t) (k : ℕ) (x : ℝ) :
    k + 1 ≤ profileCount a t x ↔ x ∈ Ioc 0 (crossing a (k + 1) t) := by
  classical
  have hp := fun i => (ha i).1
  by_cases hx : 0 < x
  · have he := crossing_small ha ht hx
    have hm : Antitone (fun n => crossing a n t) :=
      antitone_nat_of_succ_le (crossing_order hp ht)
    rw [profileCount, dite_eq_left he, mem_Ioc, and_iff_right hx]
    constructor
    · intro h
      exact le_of_not_gt (Nat.find_min he h)
    · intro h
      by_contra! h'
      have hi : Nat.find he + 1 ≤ k + 1 := by omega
      exact (Nat.find_spec he).not_ge (h.trans (hm hi))
  · have he : ¬∃ n, crossing a (n + 1) t < x := by
      rintro ⟨n, hn⟩
      exact hx ((crossing_nonneg hp ht n).trans_lt hn)
    simp [profileCount, he, hx]

private theorem profile_measurable (ha : ∀ n, 0 ≤ a n ∧ a n ≤ Λ) (ht : 0 ≤ t) :
    Measurable (profileCount a t) := by
  have hm (k : ℕ) : MeasurableSet {x | k ≤ profileCount a t x} := by
    cases k with
    | zero => simp
    | succ k =>
      rw [show {x | k + 1 ≤ profileCount a t x} = Ioc 0 (crossing a (k + 1) t)
        from Set.ext (profile_iff ha ht k)]
      exact measurableSet_Ioc
  intro B _
  rw [show profileCount a t ⁻¹' B = ⋃ n ∈ B, {x | profileCount a t x = n} by
    ext x; simp]
  refine MeasurableSet.biUnion (Set.to_countable B) (fun n _ => ?_)
  rw [show {x | profileCount a t x = n} = {x | n ≤ profileCount a t x} \
      {x | n + 1 ≤ profileCount a t x} by
    ext x
    change profileCount a t x = n ↔ n ≤ profileCount a t x ∧ ¬n + 1 ≤ profileCount a t x
    omega]
  exact (hm n).inter (hm (n + 1)).compl

private theorem uniform_prob : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩

/-- A uniform choice in (0,1] gives precisely the prescribed count
marginals at every nonnegative time. -/
theorem profile_tail (ha : ∀ n, 0 ≤ a n ∧ a n ≤ Λ) (ht : 0 ≤ t) (n : ℕ) :
    countTail (volume.restrict (Ioc 0 1)) (profileCount a) n t = crossing a n t := by
  have := uniform_prob
  cases n with
  | zero => simp [countTail, crossing]
  | succ k =>
    have hp := fun i => (ha i).1
    have hm : Antitone (fun n => crossing a n t) :=
      antitone_nat_of_succ_le (crossing_order hp ht)
    have hu : crossing a (k + 1) t ≤ 1 := hm (Nat.zero_le (k + 1))
    rw [countTail, show {x | k + 1 ≤ profileCount a t x} = Ioc 0 (crossing a (k + 1) t)
      from Set.ext (profile_iff ha ht k), measureReal_restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Ioc_subset_Ioc_right hu), Real.volume_real_Ioc, sub_zero,
      max_eq_left (crossing_nonneg hp ht k)]

/-- Existence of a monotone count process solving the forward equation
at every level, for arbitrary bounded nonnegative rates indexed by
the number of completed cycles. -/
theorem profile_law (ha : ∀ n, 0 ≤ a n ∧ a n ≤ Λ) (T : ℝ) :
    JumpLaw (volume.restrict (Ioc 0 1)) (profileCount a)
      (fun s x => a (profileCount a s x)) T where
  start x := by
    by_contra! h
    have hi := (profile_iff ha (le_refl _) 0 x).mp (Nat.pos_of_ne_zero h)
    simp [crossing_zero] at hi
  increasing x s hs t ht hst := by
    change profileCount a s x ≤ profileCount a t x
    cases h : profileCount a s x with
    | zero => exact Nat.zero_le _
    | succ k =>
      obtain ⟨hx, hu⟩ := (profile_iff ha hs.1 k x).mp h.ge
      exact (profile_iff ha ht.1 k x).mpr ⟨hx, hu.trans
        (crossing_time (fun i => (ha i).1) _ hs.1 ht.1 hst)⟩
  measurable _ ht := profile_measurable ha ht.1
  continuous k := (crossing_cont a (k + 1)).continuousOn.congr
    (fun _ ht => profile_tail ha ht.1 _)
  nonneg _ _ _ := (ha _).1
  integrable t ht := by
    have := uniform_prob
    have hm := profile_measurable ha ht.1.le
    refine (integrable_const Λ).mono' ((measurable_of_countable a).comp hm).aestronglyMeasurable
      (ae_of_all _ (fun x => ?_))
    rw [Real.norm_of_nonneg (ha _).1]
    exact (ha _).2
  forward k t ht := by
    have := uniform_prob
    have hm := profile_measurable ha ht.1.le
    have hs : MeasurableSet {x | profileCount a t x = k} :=
      measurableSet_eq_fun hm measurable_const
    rw [setIntegral_congr_fun (g := fun _ => a k) hs (fun _ h => congrArg a h),
      setIntegral_const, smul_eq_mul, mul_comm, level_mass (N := profileCount a) hm k,
      profile_tail ha ht.1.le, profile_tail ha ht.1.le]
    apply (crossing_deriv a k t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht.1] with s hs'
    exact profile_tail ha (le_of_lt hs') _

/-- Any deterministic sequence of bounded shifts from rest is compatible
with the six-beam crossing law. -/
theorem cooling_profile (v : ℕ → ℝ) (h0 : v 0 = 0)
    (hs : ∀ j, |v (j + 1) - v j| ≤ 2 / 4500) :
    ∃ (P : Measure ℝ) (N : ℝ → ℝ → ℕ), IsProbabilityMeasure P ∧
      CoolingRun P N (fun j _ => v j) := by
  let a := fun j => movingRate 1 (-1 / 2) (1 / 3) (v j)
  have ha : ∀ n, 0 ≤ a n ∧ a n ≤ 15 / 28 := by
    intro n
    obtain ⟨hl, hh⟩ := moving_cap (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (-1 / 2) (v n)
    exact ⟨hl, hh.trans (by norm_num)⟩
  exact ⟨_, profileCount a, uniform_prob, profile_law ha 50,
    fun _ => h0, fun _ j _ => hs j⟩

private theorem aligned_step (j : ℕ) :
    |(↑(j + 1) : ℝ) * (2 / 4500) - j * (2 / 4500)| ≤ 2 / 4500 := by
  rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left]
  norm_num

/-- If every kick has the maximum allowed size and the same direction,
the first excursion occurs precisely at the 76th cycle. -/
theorem aligned_exit {Ω : Type*} (n : Ω → ℕ) :
    exitSet n (fun j _ => j * (2 / 4500)) (1 / 30) = {ω | 76 ≤ n ω} := by
  apply Set.Subset.antisymm
  · exact exit_subset (m := 75) (U := 0) (by simp) (fun _ j _ => aligned_step j)
      (by norm_num) (by norm_num)
  · exact fun _ h => ⟨76, h, by norm_num⟩

/-- One explicit cooling run has all kicks aligned, hence the threshold
76 is sharp for its motion. -/
theorem aligned_profile :
    ∃ (P : Measure ℝ) (N : ℝ → ℝ → ℕ), IsProbabilityMeasure P ∧
      CoolingRun P N (fun j _ => j * (2 / 4500)) ∧
      P.real (exitSet (N 50) (fun j _ => j * (2 / 4500)) (1 / 30)) =
        countTail P N 76 50 := by
  obtain ⟨P, N, hp, h⟩ := cooling_profile (fun j => j * (2 / 4500)) (by simp) aligned_step
  exact ⟨P, N, hp, h, by rw [aligned_exit]; rfl⟩

/-- The construction at constant rate gives the ordinary Poisson law. -/
theorem crossing_const (hΛ : 0 ≤ Λ) (n : ℕ) (ht : 0 ≤ t) :
    crossing (fun _ => Λ) n t = poissonTail n (Λ * t) := by
  induction n generalizing t with
  | zero => simp [crossing]
  | succ n ih =>
    refine le_antisymm ((crossing_flux (a := fun _ => Λ) (fun _ => ⟨hΛ, le_rfl⟩) t).le_poisson
      hΛ _ ⟨ht, le_rfl⟩) ?_
    rw [← sub_nonpos]
    refine flux_comparison (f := fun s => poissonTail (n + 1) (Λ * s) -
      crossing (fun _ => Λ) (n + 1) s) (Λ := Λ)
      (((poisson_flux Λ t).continuous n).sub (crossing_cont _ _).continuousOn)
      ?_ ?_ ⟨ht, le_rfl⟩
    · simp [crossing_zero]
    · intro s hs
      refine ⟨_, (poisson_deriv n Λ s).fun_sub (crossing_deriv (fun _ => Λ) n s), ?_⟩
      rw [ih hs.1.le]
      exact le_of_eq (by ring)

/-- The general exit estimate is attained. Unit intensity with aligned
maximal kicks gives precisely the Poisson tail at the threshold, under
the stated crossing and impulse assumptions. -/
theorem unit_rate_witness :
    ∃ (P : Measure ℝ) (N : ℝ → ℝ → ℕ) (u : ℕ → ℝ → ℝ), IsProbabilityMeasure P ∧
      JumpLaw P N (fun _ _ => 1) 50 ∧ (∀ x, u 0 x = 0) ∧
      (∀ x j, j < N 50 x → |u (j + 1) x - u j x| ≤ 2 / 4500) ∧
      P.real (exitSet (N 50) u (1 / 30)) = poissonTail 76 50 := by
  have ha : ∀ n : ℕ, 0 ≤ (fun _ => (1 : ℝ)) n ∧ (fun _ => (1 : ℝ)) n ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  refine ⟨_, profileCount (fun _ => 1), (fun j _ => j * (2 / 4500)), uniform_prob,
    profile_law ha 50, by simp, fun _ j _ => aligned_step j, ?_⟩
  rw [aligned_exit]
  change countTail _ _ 76 50 = _
  rw [profile_tail ha (by norm_num), crossing_const zero_le_one _ (by norm_num), one_mul]

end
end PhyslibColdAtoms.Doppler.Recoil
