/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.VortexCell
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# When vertex samples recover the winding of a field

## Overview

On each edge of an oriented face, follow a continuous real phase of the nonzero
complex field, measured in turns. Each edge can choose its own starting branch.
The sum of the four phase changes is independent of those choices.

If the phase changes by less than half a turn in magnitude on each edge, the
shortest increments between the four vertex samples recover this sum. A bound
on the phase derivative times the sample spacing suffices. On a spacetime face
this product can use a spatial gradient on one edge and a temporal frequency
on the next. Errors of at most `ε` turns at each vertex cost a margin of `2ε`
on every edge.

The continuous edge lifts and any derivative bounds are hypotheses. Regular
samples alone can miss whole turns. If a continuous field fills the face, a
nonzero recovered winding forces a zero away from the sampled edges. This
gives neither the number of zeros nor their positions or connections.

## Key results

* `liftedTurns_eq` and `liftedTurns_integer` give the same integer total
  for any two continuous lifts.
* `winding_of_short_edges` recovers the lifted total from four vertex phases.
* `winding_stable` bounds the effect of circular errors, including a change
  of branch at a sample.
* `winding_of_rate` combines the rate, spacing and error bounds.
* `exists_zero_of_winding` forces a zero in a simply connected, locally
  path-connected filling when the recovered winding is nonzero.
* `exists_zero_in_convex_face` applies the short-edge criterion directly
  on a convex region such as a closed rectangle.
* `quarter_turns` and `missed_turns` exhibit a resolved winding and aliasing.
-/

namespace PhyslibColdAtoms.Simulation.VortexSampling

open VortexCell Real Set

/-- Unit complex phase of a real number of turns. -/
noncomputable def phase (u : ℝ) : Circle := Circle.exp (u * (2 * π))

/-- Two representatives of the same phase differ by a whole number of turns. -/
theorem phase_eq_iff {a b : ℝ} : phase a = phase b ↔ ∃ k : ℤ, a = b + k := by
  unfold phase
  rw [Circle.exp_eq_exp]
  exact exists_congr fun _ => by rw [← add_mul, mul_left_inj' (show 2 * π ≠ 0 by positivity)]

/-- On edge `i` the parameter runs from zero to `h i` towards vertex `i + 1`
modulo four. The field `ψ` is continuous, nonzero and agrees at the joins.
The continuous lift `φ` represents its normalised value and agrees with the
vertex sample `p i` up to whole turns. -/
structure LiftedFace (ψ : Fin 4 → ℝ → ℂ) (p h : Fin 4 → ℝ) (φ : Fin 4 → ℝ → ℝ) : Prop where
  spacing (i) : 0 < h i
  field_continuous (i) : ContinuousOn (ψ i) (Icc 0 (h i))
  nonzero (i) (x) : x ∈ Icc 0 (h i) → ψ i x ≠ 0
  join (i) : ψ i (h i) = ψ (i + 1) 0
  continuous (i) : ContinuousOn (φ i) (Icc 0 (h i))
  lift (i) (x) : x ∈ Icc 0 (h i) → (phase (φ i x) : ℂ) = ψ i x / ↑‖ψ i x‖
  sample (i) : phase (φ i 0) = phase (p i)

/-- Total change of the lifted phase round the four oriented edges, in turns. -/
noncomputable def liftedTurns (φ : Fin 4 → ℝ → ℝ) (h : Fin 4 → ℝ) : ℝ :=
  ∑ i, (φ i (h i) - φ i 0)

variable {ψ : Fin 4 → ℝ → ℂ} {p q h : Fin 4 → ℝ} {φ χ : Fin 4 → ℝ → ℝ}

/-- Two choices of continuous lifts of the same field give the same total,
even when the vertex representatives differ. On each connected interval
the difference of the lifts is constant by uniqueness for the circle covering. -/
theorem liftedTurns_eq (A : LiftedFace ψ p h φ) (B : LiftedFace ψ q h χ) :
    liftedTurns φ h = liftedTurns χ h := by
  apply Finset.sum_congr rfl
  intro i _
  let g := fun x => (φ i x - χ i x) * (2 * π)
  have hc : ContinuousOn g (Icc 0 (h i)) :=
    ((A.continuous i).sub (B.continuous i)).mul continuousOn_const
  have hone (x) (hx : x ∈ Icc 0 (h i)) : Circle.exp (g x) = 1 := by
    dsimp [g]
    rw [sub_mul, Circle.exp_sub, div_eq_one]
    exact Circle.ext ((A.lift i x hx).trans (B.lift i x hx).symm)
  have he := Circle.isCoveringMap_exp.constOn_of_comp isPreconnected_Icc hc
    (fun x hx y hy => (hone x hx).trans (hone y hy).symm)
    (right_mem_Icc.mpr (A.spacing i).le) (left_mem_Icc.mpr (A.spacing i).le)
  have hd := mul_right_cancel₀ (show 2 * π ≠ 0 by positivity) he
  linarith

private theorem end_phase (A : LiftedFace ψ p h φ) (i : Fin 4) :
    phase (φ i (h i)) = phase (p (i + 1)) := by
  refine Eq.trans ?_ (A.sample (i + 1))
  apply Circle.ext
  rw [A.lift i _ (right_mem_Icc.mpr (A.spacing i).le),
    A.lift (i + 1) _ (left_mem_Icc.mpr (A.spacing (i + 1)).le), A.join]

private theorem next_sum (f : Fin 4 → ℝ) : ∑ i, f (i + 1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) f

/-- Around a closed boundary the total is an integer even at arbitrarily
coarse spacing. Only whole turns can separate the branches at a join. -/
theorem liftedTurns_integer (A : LiftedFace ψ p h φ) :
    ∃ n : ℤ, liftedTurns φ h = n := by
  choose k hk using fun i => phase_eq_iff.mp ((end_phase A i).trans (A.sample (i + 1)).symm)
  refine ⟨∑ i, k i, ?_⟩
  unfold liftedTurns
  simp_rw [hk]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, next_sum (fun i => φ i 0), Int.cast_sum]
  abel

private theorem step_of_branch {a b d : ℝ} (k : ℤ) (hk : b - a = d + k) (hd : |d| < 1/2) :
    step a b = d := by
  have hr : round (b - a) = k := by
    rw [round_eq_iff, Set.mem_Ico]
    constructor <;> linarith [abs_lt.mp hd]
  rw [step, hr, hk, add_sub_cancel_right]

/-- On a sufficiently short edge the sampled principal increment equals the
actual change of the lift, whatever its starting branch. -/
theorem step_of_short_edge (A : LiftedFace ψ p h φ) (i : Fin 4)
    (hd : |φ i (h i) - φ i 0| < 1/2) :
    step (p i) (p (i + 1)) = φ i (h i) - φ i 0 := by
  obtain ⟨j, hj⟩ := phase_eq_iff.mp (A.sample i)
  obtain ⟨k, hk⟩ := phase_eq_iff.mp (end_phase A i)
  refine step_of_branch (j - k) ?_ hd
  rw [hk, hj, Int.cast_sub]
  abel

private theorem regular_of_bound (h : ∀ i, |step (p i) (p (i + 1))| < 1/2) :
    Regular p := ⟨h 0, h 1, h 2, h 3⟩

private theorem winding_sum (p : Fin 4 → ℝ) :
    (winding p : ℝ) = ∑ i, step (p i) (p (i + 1)) := by
  rw [winding_eq, Fin.sum_univ_four]
  rfl

/-- A strict half-turn bound on the net change of each continuous lift
guarantees recovery of the boundary winding. -/
theorem winding_of_short_edges (A : LiftedFace ψ p h φ)
    (hd : ∀ i, |φ i (h i) - φ i 0| < 1/2) :
    Regular p ∧ (winding p : ℝ) = liftedTurns φ h := by
  have he (i) := step_of_short_edge A i (hd i)
  constructor
  · apply regular_of_bound
    intro i
    rw [he]
    exact hd i
  · rw [winding_sum]
    exact Finset.sum_congr rfl fun i _ => he i

/-- If the errors at the vertices are at most `ε` turns in circular distance,
a strict margin of `2ε` below half a turn on each sampled edge preserves winding.
The two endpoint errors can have opposite signs. -/
theorem winding_stable {ε : ℝ} (herr : ∀ i, |step (p i) (q i)| ≤ ε)
    (hmargin : ∀ i, |step (p i) (p (i + 1))| + 2 * ε < 1/2) :
    Regular q ∧ winding q = winding p := by
  let e := fun i => step (p i) (q i)
  have hb (i) : |step (p i) (p (i + 1)) + (e (i + 1) - e i)| < 1/2 := by
    have h := abs_add_le (step (p i) (p (i + 1))) (e (i + 1) - e i)
    have he : ∀ j, |e j| ≤ ε := herr
    linarith [hmargin i, he i, he (i + 1), abs_sub (e (i + 1)) (e i)]
  have hq (i) : step (q i) (q (i + 1)) =
      step (p i) (p (i + 1)) + (e (i + 1) - e i) := by
    refine step_of_branch (round (p (i + 1) - p i) +
      round (q (i + 1) - p (i + 1)) - round (q i - p i)) ?_ (hb i)
    unfold e step
    push_cast
    abel
  constructor
  · apply regular_of_bound
    intro i
    rw [hq]
    exact hb i
  · apply Int.cast_injective (α := ℝ)
    rw [winding_sum, winding_sum]
    simp_rw [hq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, next_sum e]
    simp

/-- A bound `R i` in turns per unit length or time on each phase derivative
gives a sampling rule with vertex errors. The spacing times that bound, plus
twice the error, must be strictly less than half a turn. -/
theorem winding_of_rate (A : LiftedFace ψ p h φ) {ω : Fin 4 → ℝ → ℝ} {R : Fin 4 → ℝ} {ε : ℝ}
    (hd : ∀ i x, x ∈ Icc 0 (h i) → HasDerivWithinAt (φ i) (ω i x) (Icc 0 (h i)) x)
    (hr : ∀ i x, x ∈ Ico 0 (h i) → |ω i x| ≤ R i)
    (herr : ∀ i, |step (p i) (q i)| ≤ ε) (hs : ∀ i, R i * h i + 2 * ε < 1/2) :
    Regular q ∧ (winding q : ℝ) = liftedTurns φ h := by
  have hb (i) : |φ i (h i) - φ i 0| ≤ R i * h i := by
    simpa only [Real.norm_eq_abs, sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' (hd i)
        (fun x hx => by rw [Real.norm_eq_abs]; exact hr i x hx)
        (h i) (right_mem_Icc.mpr (A.spacing i).le)
  have hε := (abs_nonneg _).trans (herr 0)
  have hshort (i) : |φ i (h i) - φ i 0| < 1/2 := by linarith [hb i, hs i]
  have hm (i) : |step (p i) (p (i + 1))| + 2 * ε < 1/2 := by
    rw [step_of_short_edge A i (hshort i)]
    linarith [hb i, hs i]
  obtain ⟨reg, he⟩ := winding_stable herr hm
  exact ⟨reg, he ▸ (winding_of_short_edges A hshort).2⟩

variable {X : Type*} [TopologicalSpace X] {f : X → ℂ} {γ : Fin 4 → ℝ → X}

/-- A continuous field on the filled face restricts to the four edge fields
along paths which close in the domain. Take `X` to be the closed face itself
to localise the resulting zero to that face. -/
structure Filling (ψ : Fin 4 → ℝ → ℂ) (h : Fin 4 → ℝ)
    (f : X → ℂ) (γ : Fin 4 → ℝ → X) : Prop where
  continuous : Continuous f
  edge (i) : ContinuousOn (γ i) (Icc 0 (h i))
  join (i) : γ i (h i) = γ (i + 1) 0
  restrict (i) (x) : x ∈ Icc 0 (h i) → f (γ i x) = ψ i x

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

private theorem global_phase (hf : Continuous f) (hn : ∀ z, f z ≠ 0) (z₀ : X) :
    ∃ u : X → ℝ, Continuous u ∧ ∀ z, (phase (u z) : ℂ) = f z / ↑‖f z‖ := by
  have hc := hf.div₀ (Complex.continuous_ofReal.comp hf.norm)
    (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn z)))
  have hunit (z) : f z / (↑‖f z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hn z))]
  let g : C(X, Circle) := ⟨fun z => ⟨_, hunit z⟩, hc.subtype_mk hunit⟩
  obtain ⟨v, ⟨_, hv⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    g z₀ _ (Circle.exp_arg (g z₀))
  refine ⟨fun z => v z / (2 * π), v.continuous.div_const _, ?_⟩
  intro z
  rw [phase, div_mul_cancel₀ _ (show 2 * π ≠ 0 by positivity)]
  exact congrArg (fun w : Circle => (w : ℂ)) (congrFun hv z)

/-- A nonzero recovered winding forces a zero away from all four edge paths.
Supply the recovery equality from `winding_of_short_edges` or `winding_of_rate`.
Otherwise an everywhere nonzero field would admit one continuous phase on
the filling, whose changes telescope around the closed boundary. -/
theorem exists_zero_of_winding (A : LiftedFace ψ p h φ) (B : Filling ψ h f γ)
    (hrecover : (winding q : ℝ) = liftedTurns φ h) (hw : winding q ≠ 0) :
    ∃ z, f z = 0 ∧ ∀ i x, x ∈ Icc 0 (h i) → z ≠ γ i x := by
  suffices hz : ∃ z, f z = 0 by
    obtain ⟨z, hz⟩ := hz
    refine ⟨z, hz, ?_⟩
    rintro i x hx rfl
    exact A.nonzero i x hx ((B.restrict i x hx).symm.trans hz)
  by_contra! hn
  obtain ⟨u, hu, hphase⟩ := global_phase B.continuous hn (γ 0 0)
  have C : LiftedFace ψ (fun i => u (γ i 0)) h (fun i => u ∘ γ i) := {
    spacing := A.spacing
    field_continuous := A.field_continuous
    nonzero := A.nonzero
    join := A.join
    continuous i := hu.comp_continuousOn (B.edge i)
    lift i x hx := by rw [Function.comp_apply, hphase, B.restrict i x hx]
    sample _ := rfl }
  apply (Int.cast_ne_zero (α := ℝ)).mpr hw
  rw [hrecover, liftedTurns_eq A C]
  simp only [liftedTurns, Function.comp_apply, B.join]
  rw [Finset.sum_sub_distrib, next_sum (fun i => u (γ i 0)), sub_self]

/-- On a convex face, nonzero sampled winding and the strict half-turn
bound force a zero of the continuous field away from the four edge paths.
If those paths trace the whole boundary, the zero lies in the interior. -/
theorem exists_zero_in_convex_face {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {F : s → ℂ} {path : Fin 4 → ℝ → s} (hs : Convex ℝ s)
    (A : LiftedFace ψ p h φ) (B : Filling ψ h F path)
    (hd : ∀ i, |φ i (h i) - φ i 0| < 1/2) (hw : winding p ≠ 0) :
    ∃ z, F z = 0 ∧ ∀ i x, x ∈ Icc 0 (h i) → z ≠ path i x := by
  have : ContractibleSpace s := hs.contractibleSpace ⟨_, (path 0 0).property⟩
  have : LocallyPathConnectedSpace s := hs.locallyPathConnectedSpace
  exact exists_zero_of_winding A B (winding_of_short_edges A hd).2 hw

private theorem unit_field (hc : ∀ i, Continuous (φ i))
    (ha : ∀ i, φ i 0 = p i) (hb : ∀ i, phase (φ i 1) = phase (p (i + 1))) :
    LiftedFace (fun i x => ↑(phase (φ i x))) p (fun _ => 1) φ where
  spacing _ := zero_lt_one
  field_continuous i := by
    simp only [phase, Circle.coe_exp]
    have := hc i
    fun_prop
  nonzero _ _ _ := Circle.coe_ne_zero _
  join i := by rw [hb, ha]
  continuous i := (hc i).continuousOn
  lift _ _ _ := by simp
  sample i := by rw [ha]

/-- A unit-amplitude field making one quarter turn on each unit edge.
Errors up to a tenth of a turn at each vertex still give winding one. -/
theorem quarter_turns :
    let p : Fin 4 → ℝ := fun i => i.val / 4
    let φ : Fin 4 → ℝ → ℝ := fun i x => (i.val + x) / 4
    LiftedFace (fun i x => ↑(phase (φ i x))) p (fun _ => 1) φ ∧
      ∀ q : Fin 4 → ℝ, (∀ i, |step (p i) (q i)| ≤ 1/10) → Regular q ∧ winding q = 1 := by
  intro p φ
  have A : LiftedFace (fun i x => ↑(phase (φ i x))) p (fun _ => 1) φ := by
    apply unit_field (fun _ => by unfold φ; fun_prop) (fun _ => by simp [φ, p])
    intro i
    rw [phase_eq_iff]
    fin_cases i
    · exact ⟨0, by norm_num [φ, p, Fin.add_def]⟩
    · exact ⟨0, by norm_num [φ, p, Fin.add_def]⟩
    · exact ⟨0, by norm_num [φ, p, Fin.add_def]⟩
    · exact ⟨1, by norm_num [φ, p, Fin.add_def]⟩
  refine ⟨A, ?_⟩
  intro q herr
  have hd (i : Fin 4) (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (φ i) (1/4) (Icc 0 1) x :=
    (((hasDerivAt_id' x).const_add (i.val : ℝ)).div_const 4).hasDerivWithinAt
  obtain ⟨reg, he⟩ := winding_of_rate A (ω := fun _ _ => 1/4) (R := fun _ => 1/4)
    hd (by norm_num) herr (by norm_num)
  refine ⟨reg, ?_⟩
  norm_num [liftedTurns, Fin.sum_univ_four, φ] at he
  exact_mod_cast he

/-- One complete turn along each edge produces four turns in total.
All four phases at the vertices are zero modulo one, giving a regular
sample with winding zero. -/
theorem missed_turns :
    let φ : Fin 4 → ℝ → ℝ := fun _ x => x
    let p : Fin 4 → ℝ := fun _ => 0
    LiftedFace (fun i x => ↑(phase (φ i x))) p (fun _ => 1) φ ∧
      Regular p ∧ winding p = 0 ∧ liftedTurns φ (fun _ => 1) = 4 := by
  intro φ p
  refine ⟨unit_field (fun _ => continuous_id) (fun _ => rfl) ?_, ?_⟩
  · intro i
    exact phase_eq_iff.mpr ⟨1, by norm_num [φ, p]⟩
  · norm_num [Regular, step, winding, liftedTurns, φ, p, Fin.sum_univ_four]

end PhyslibColdAtoms.Simulation.VortexSampling
