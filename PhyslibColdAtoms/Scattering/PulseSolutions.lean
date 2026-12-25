/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AtomPlaces
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# The equation of motion in the beams has exactly one solution for each start

## Overview

The lasers are switched on and off, so the right side of the equation of motion jumps in time. Between two switches it changes continuously on each wave, and the solutions on short times join up.

## Key results

* `Lasers.Moves.unique` : **two solutions with the same start are equal**, by Grönwall's lemma.
* `Lasers.Switched` : functions of time that are continuous up to switches.
* `Lasers.solvable` : **every start has a solution**, by Picard's theorem on short times.
* `exists_pairFlight`, `PairFlight.unique` : every pair has exactly one flight through its two pulses.

## Hypotheses

Those of `Lasers.Regular`. For the pair, the strengths of the beams are bounded.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate NNReal

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι]

/-! ## A. No other solution -/

namespace Lasers

variable {L : Lasers ι S} {A B : ℝ}

/-- **Two solutions with the same start are equal.** -/
theorem Moves.unique (hL : L.Regular A B) (hA : 0 ≤ A) {T s₀ s₁ : ℝ} {a b : ℝ → ι → Packet S} (ha : L.Moves T s₀ s₁ a) (hb : L.Moves T s₀ s₁ b) (h : a s₀ = b s₀) :
    ∀ s ∈ Icc s₀ s₁, a s = b s := fun s hs => by
  have k := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => a s - b s) (f' := fun s => L.push T s (a s) - L.push T s (b s)) (δ := 0)
    (K := Fintype.card ι * (A * B)) (ε := 0) (a := s₀) (b := s₁) (ha.cont.sub hb.cont) (fun s hs => (ha.deriv s hs).sub (hb.deriv s hs)) (by simp [h])
    (fun s _ => by rw [push_sub, add_zero]; exact norm_push_le hL hA T s _) s hs
  rw [gronwallBound_ε0_δ0] at k
  exact sub_eq_zero.1 (norm_le_zero_iff.1 k)

/-! ## B. A solution on a short time -/

/-- Every start has a solution. -/
def Solvable (L : Lasers ι S) (T s₀ s₁ : ℝ) : Prop := ∀ x, ∃ a, L.Moves T s₀ s₁ a ∧ a s₀ = x

lemma solvable_self (T s : ℝ) : L.Solvable T s s := fun x => ⟨fun _ => x, ⟨continuousOn_const, fun _r hr => absurd (hr.1.trans_lt hr.2) (lt_irrefl _)⟩, rfl⟩

/-- Solutions on two times, one after the other, are one solution. -/
lemma Solvable.trans {T s₀ s₁ s₂ : ℝ} (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h : L.Solvable T s₀ s₁) (h' : L.Solvable T s₁ s₂) : L.Solvable T s₀ s₂ := fun x => by
  classical
  obtain ⟨a, ha, a0⟩ := h x
  obtain ⟨b, hb, b0⟩ := h' (a s₁)
  have ea : ∀ s ≤ s₁, (if s ≤ s₁ then a s else b s) = a s := fun s hs => ite_eq_left hs
  have eb : ∀ s, s₁ ≤ s → (if s ≤ s₁ then a s else b s) = b s := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · rw [ite_eq_left le_rfl, b0]
    · exact ite_eq_right hs.not_ge
  refine ⟨fun s => if s ≤ s₁ then a s else b s, ⟨?_, fun s hs => ?_⟩, (ea _ h01).trans a0⟩
  · rw [← Icc_union_Icc_eq_Icc h01 h12]
    exact (ha.cont.congr fun s hs => ea s hs.2).union_of_isClosed (hb.cont.congr fun s hs => eb s hs.1) isClosed_Icc isClosed_Icc
  · rcases lt_or_ge s s₁ with h1 | h1
    · have d := ha.deriv s ⟨hs.1, h1⟩
      rw [ea s h1.le]
      refine d.congr_of_eventuallyEq ?_ (ea s h1.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with r hr using ea r (le_of_lt hr)
    · have d := hb.deriv s ⟨h1, hs.2⟩
      rw [eb s h1]
      exact d.congr (fun r hr => eb r (h1.trans hr)) (eb s h1)

/-- The push changes continuously in time, for strengths that do. -/
lemma continuous_push (hL : L.Regular A B) (cs : ∀ i j, Continuous (L.strength i j)) (T : ℝ) (x : ι → Packet S) : Continuous fun s => L.push T s x := by
  have cU : ∀ (E : S → ℝ), Continuous E → ∀ f : Packet S, Continuous fun s : ℝ => mult (fun κ => ph (s * E κ)) f := fun E cE f =>
    continuous_iff_continuousAt.2 fun s => tendsto_mult (C := 1) (Eventually.of_forall fun r => by unfold ph; have := cE.measurable; fun_prop)
      (Eventually.of_forall fun r κ => (norm_ph _).le) (tame_ph (cE.measurable.const_mul s))
      (fun κ => (show Continuous fun r : ℝ => ph (r * E κ) by unfold ph; fun_prop).tendsto s) f
  have joint : ∀ (E : S → ℝ), Continuous E → ∀ y : ℝ → Packet S, Continuous y → Continuous fun s : ℝ => mult (fun κ => ph (s * E κ)) (y s) := fun E cE y cy => by
    refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have z : Tendsto (fun r => ‖y r - y s‖ + ‖mult (fun κ => ph (r * E κ)) (y s) - mult (fun κ => ph (s * E κ)) (y s)‖) (𝓝 s) (𝓝 0) := by
      have z1 := tendsto_iff_norm_sub_tendsto_zero.1 (cy.tendsto s)
      have z2 := tendsto_iff_norm_sub_tendsto_zero.1 ((cU E cE (y s)).tendsto s)
      simpa using z1.add z2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) z
    have e : mult (fun κ => ph (r * E κ)) (y r) - mult (fun κ => ph (s * E κ)) (y s) =
        mult (fun κ => ph (r * E κ)) (y r - y s) + (mult (fun κ => ph (r * E κ)) (y s) - mult (fun κ => ph (s * E κ)) (y s)) := by rw [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_left (le_of_eq ?_) _)
    exact norm_mult_ph (cE.measurable.const_mul r) _
  refine continuous_pi fun i => ?_
  have one : ∀ j, Continuous fun s : ℝ => mult (fun κ => ph (-(s * L.energy j κ))) (x j) := fun j => by
    have := cU (fun κ => -L.energy j κ) (hL.energy j).neg (x j)
    simpa only [mul_neg] using this
  have two : ∀ j, Continuous fun s : ℝ => mult (fun κ => ph (s * L.energy i κ)) (atPlace (L.profile i j) T (mult (fun κ => ph (-(s * L.energy j κ))) (x j))) := fun j =>
    joint _ (hL.energy i) _ ((atPlace (L.profile i j) T).continuous.comp (one j))
  exact (continuous_finsetSum _ fun j _ => (cs i j).smul (two j)).const_smul (-Complex.I)

/-- **A solution on a short time**, for strengths that are continuous during that time. -/
lemma solvable_short (hL : L.Regular A B) (hA : 0 ≤ A) (cs : ∀ i j, Continuous (L.strength i j)) (T : ℝ) {s₀ s₁ : ℝ} (h : s₀ ≤ s₁)
    (hs : Fintype.card ι * (A * B) * (s₁ - s₀) ≤ 1 / 2) : L.Solvable T s₀ s₁ := fun x => by
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = max 0 (Fintype.card ι * (A * B)) := ⟨⟨_, le_max_left _ _⟩, rfl⟩
  have nK : ∀ s (y : ι → Packet S), ‖L.push T s y‖ ≤ K * ‖y‖ := fun s y =>
    (norm_push_le hL hA T s y).trans (mul_le_mul_of_nonneg_right (by rw [hK]; exact le_max_right _ _) (norm_nonneg _))
  have hs' : (K : ℝ) * (s₁ - s₀) ≤ 1 / 2 := by
    rw [hK]
    rcases max_choice 0 ((Fintype.card ι : ℝ) * (A * B)) with e | e <;> rw [e]
    · linarith
    · exact hs
  have pl : IsPicardLindelof (fun s => L.push T s) (tmin := s₀) (tmax := s₁) ⟨s₀, le_rfl, h⟩ x (‖x‖₊) 0 (K * (2 * ‖x‖₊)) K := by
    refine ⟨fun s _ => LipschitzOnWith.of_dist_le_mul fun y _ z _ => ?_, fun y _ => (continuous_push hL cs T y).continuousOn, fun s _ y hy => ?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm, push_sub]; exact nK s _
    · refine (nK s y).trans ?_
      push_cast
      refine mul_le_mul_of_nonneg_left ?_ K.2
      have h1 : ‖y - x‖ ≤ ‖x‖ := by simpa [dist_eq_norm] using hy
      have h2 := norm_add_le (y - x) x
      rw [sub_add_cancel] at h2
      linarith
    · push_cast
      rw [sub_self, max_eq_left (sub_nonneg.2 h), sub_zero]
      nlinarith [norm_nonneg x]
  obtain ⟨a, a0, ha⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨a, ⟨fun s hs => (ha s hs).continuousWithinAt, fun s hs => ?_⟩, a0⟩
  exact (ha s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)

/-! ## C. Lasers that are switched on and off -/

/-- A function of time that is continuous up to switches: just after and just before each time it agrees with a continuous one. -/
def Switched {V : Type*} [TopologicalSpace V] (f : ℝ → V) : Prop :=
  ∀ s, (∃ ε > 0, ∃ g, Continuous g ∧ EqOn f g (Ico s (s + ε))) ∧ ∃ ε > 0, ∃ g, Continuous g ∧ EqOn f g (Ico (s - ε) s)

lemma Switched.map {V V' : Type*} [TopologicalSpace V] [TopologicalSpace V'] {f : ℝ → V} (h : Switched f) {u : V → V'} (hu : Continuous u) : Switched fun s => u (f s) := fun s => by
  obtain ⟨⟨ε, hε, g, cg, eg⟩, ε', hε', g', cg', eg'⟩ := h s
  exact ⟨⟨ε, hε, u ∘ g, hu.comp cg, fun r hr => congrArg u (eg hr)⟩, ε', hε', u ∘ g', hu.comp cg', fun r hr => congrArg u (eg' hr)⟩

lemma Switched.prodMk {V V' : Type*} [TopologicalSpace V] [TopologicalSpace V'] {f : ℝ → V} {f' : ℝ → V'} (h : Switched f) (h' : Switched f') : Switched fun s => (f s, f' s) := fun s => by
  obtain ⟨⟨ε, hε, g, cg, eg⟩, ε', hε', g', cg', eg'⟩ := h s
  obtain ⟨⟨δ, hδ, k, ck, ek⟩, δ', hδ', k', ck', ek'⟩ := h' s
  refine ⟨⟨min ε δ, lt_min hε hδ, fun r => (g r, k r), cg.prodMk ck, fun r hr => ?_⟩, min ε' δ', lt_min hε' hδ', fun r => (g' r, k' r), cg'.prodMk ck', fun r hr => ?_⟩
  · exact Prod.ext (eg ⟨hr.1, hr.2.trans_le (by linarith [min_le_left ε δ])⟩) (ek ⟨hr.1, hr.2.trans_le (by linarith [min_le_right ε δ])⟩)
  · exact Prod.ext (eg' ⟨by linarith [min_le_left ε' δ', hr.1], hr.2⟩) (ek' ⟨by linarith [min_le_right ε' δ', hr.1], hr.2⟩)

/-- A pulse from the time `c` to the time `d` is switched on once and off once. -/
lemma switched_cut {p : ℝ → ℝ} (hp : Continuous p) (c d : ℝ) : Switched fun s => if s ∈ Ico c d then p s else 0 := fun s => by
  constructor
  · rcases lt_or_ge s c with h | h
    · exact ⟨c - s, by linarith, 0, continuous_const, fun r hr => ite_eq_right fun h' => by linarith [h'.1, hr.2]⟩
    · rcases lt_or_ge s d with h1 | h1
      · exact ⟨d - s, by linarith, p, hp, fun r hr => ite_eq_left ⟨h.trans hr.1, by linarith [hr.2]⟩⟩
      · exact ⟨1, one_pos, 0, continuous_const, fun r hr => ite_eq_right fun h' => by linarith [h'.2, hr.1]⟩
  · rcases le_or_gt s c with h | h
    · exact ⟨1, one_pos, 0, continuous_const, fun r hr => ite_eq_right fun h' => by linarith [h'.1, hr.2]⟩
    · rcases le_or_gt s d with h1 | h1
      · exact ⟨s - c, by linarith, p, hp, fun r hr => ite_eq_left ⟨by linarith [hr.1], hr.2.trans_le h1⟩⟩
      · exact ⟨s - d, by linarith, 0, continuous_const, fun r hr => ite_eq_right fun h' => by linarith [h'.2, hr.1]⟩

/-- Between two switches there are solutions on short times. -/
lemma solvable_between (hL : L.Regular A B) (T : ℝ) {c d : ℝ} (hcd : c ≤ d) {g : ℝ → ι → ι → ℂ} (cg : Continuous g) (eg : EqOn (fun s i j => L.strength i j s) g (Ico c d)) :
    ∃ ε > 0, ∀ a b, c ≤ a → a ≤ b → b ≤ d → b - a ≤ ε → L.Solvable T a b := by
  obtain ⟨A', hA'⟩ := isCompact_Icc.exists_bound_of_continuousOn (cg.continuousOn (s := Icc c d))
  have A0 : 0 ≤ A' := (norm_nonneg _).trans (hA' c ⟨le_rfl, hcd⟩)
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun s => max c (min s d) := ⟨_, rfl⟩
  have cq : Continuous q := by rw [hq]; fun_prop
  have mq : ∀ s, q s ∈ Icc c d := fun s => by rw [hq]; exact ⟨le_max_left _ _, max_le hcd (min_le_right _ _)⟩
  have eq : ∀ s ∈ Ico c d, q s = s := fun s hs => by simp only [hq]; rw [min_eq_left hs.2.le, max_eq_right hs.1]
  obtain ⟨L', hL'⟩ : ∃ L' : Lasers ι S, L' = ⟨L.energy, fun i j s => g (q s) i j, L.profile⟩ := ⟨_, rfl⟩
  have R : L'.Regular A' B := by
    rw [hL']
    exact ⟨hL.energy, hL.profile, fun i j s => ((norm_le_pi_norm (g (q s) i) j).trans (norm_le_pi_norm (g (q s)) i)).trans (hA' _ (mq s)), hL.profile_le⟩
  have cs : ∀ i j, Continuous (L'.strength i j) := fun i j => by
    rw [hL']; exact (continuous_apply j).comp ((continuous_apply i).comp (cg.comp cq))
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Fintype.card ι * (A' * B) := ⟨_, rfl⟩
  refine ⟨1 / (2 * (|X| + 1)), by positivity, fun a b ha hab hb hh x => ?_⟩
  obtain ⟨y, hy, y0⟩ := solvable_short R A0 cs T hab (by
    rw [← hX]
    calc X * (b - a) ≤ (|X| + 1) * (1 / (2 * (|X| + 1))) := mul_le_mul ((le_abs_self X).trans (by linarith)) hh (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp) x
  refine ⟨y, ⟨hy.cont, fun s hs => ?_⟩, y0⟩
  have hs' : s ∈ Ico c d := ⟨ha.trans hs.1, hs.2.trans_le hb⟩
  have e : ∀ i j, L'.strength i j s = L.strength i j s := fun i j => by
    rw [hL']
    change g (q s) i j = _
    rw [eq s hs']
    exact (congrFun (congrFun (eg hs') i) j).symm
  have e2 : L.push T s (y s) = L'.push T s (y s) := by
    funext i
    simp only [push, e]
    rw [hL']
  rw [e2]; exact hy.deriv s hs

/-- **Every start has a solution**, for lasers that are switched on and off any number of times. -/
theorem solvable (hL : L.Regular A B) (hs : Switched fun s i j => L.strength i j s) (T : ℝ) {s₀ s₁ : ℝ} (h : s₀ ≤ s₁) : L.Solvable T s₀ s₁ := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, Z = {s | s ∈ Icc s₀ s₁ ∧ L.Solvable T s₀ s} := ⟨_, rfl⟩
  have z0 : s₀ ∈ Z := by rw [hZ]; exact ⟨⟨le_rfl, h⟩, solvable_self T s₀⟩
  have zb : BddAbove Z := ⟨s₁, fun s hs => by rw [hZ] at hs; exact hs.1.2⟩
  obtain ⟨c, hc⟩ : ∃ c, c = sSup Z := ⟨_, rfl⟩
  have c0 : s₀ ≤ c := by rw [hc]; exact le_csSup zb z0
  have c1 : c ≤ s₁ := by rw [hc]; exact csSup_le ⟨s₀, z0⟩ fun s hs => by rw [hZ] at hs; exact hs.1.2
  obtain ⟨⟨ε, hε, g, cg, eg⟩, ε', hε', g', cg', eg'⟩ := hs c
  have hcs : L.Solvable T s₀ c := by
    obtain ⟨δ, hδ, h1⟩ := solvable_between hL T (by linarith) cg' eg'
    obtain ⟨s, hsZ, hs1⟩ := exists_lt_of_lt_csSup ⟨s₀, z0⟩ (show c - min δ ε' < sSup Z by rw [← hc]; linarith [lt_min hδ hε'])
    have h2 : s ≤ c := by rw [hc]; exact le_csSup zb hsZ
    rw [hZ] at hsZ
    exact hsZ.2.trans hsZ.1.1 h2 (h1 s c (by linarith [min_le_right δ ε']) h2 le_rfl (by linarith [min_le_left δ ε']))
  rcases c1.eq_or_lt with e | hlt
  · rw [← e]; exact hcs
  · obtain ⟨δ, hδ, h1⟩ := solvable_between hL T (by linarith) cg eg
    obtain ⟨d, hd⟩ : ∃ d, d = min (min δ ε) (s₁ - c) := ⟨_, rfl⟩
    have d0 : 0 < d := by rw [hd]; exact lt_min (lt_min hδ hε) (by linarith)
    have d1 : d ≤ δ := by rw [hd]; exact (min_le_left _ _).trans (min_le_left _ _)
    have d2 : d ≤ ε := by rw [hd]; exact (min_le_left _ _).trans (min_le_right _ _)
    have d3 : d ≤ s₁ - c := by rw [hd]; exact min_le_right _ _
    have h2 : c + d ∈ Z := by
      rw [hZ]
      exact ⟨⟨by linarith, by linarith⟩, hcs.trans c0 (by linarith) (h1 c (c + d) le_rfl (by linarith) (by linarith) (by linarith))⟩
    have h3 := le_csSup zb h2
    rw [← hc] at h3
    linarith

end Lasers

/-! ## D. The two atoms of a pair -/

open Lasers

lemma switched_beam {S' : Type*} (energy : Fin 2 → S' → ℝ) (P : PulseShape) (s₀ : ℝ) (g : S' → ℝ) (φ : ℝ) : Switched fun s i j => (beam energy P s₀ g φ).strength i j s :=
  (switched_cut (p := fun s => P.strength (s - s₀) / 2) ((P.cont.comp (by fun_prop)).div_const 2) s₀ (s₀ + P.duration)).map
    (u := fun x : ℝ => fun i j => (!![0, ph (-φ); ph φ, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j * (x : ℂ)) (by fun_prop)

lemma switched_pair {S₁ S₂ ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] {L₁ : Lasers ι₁ S₁} {L₂ : Lasers ι₂ S₂} (h₁ : Switched fun s i j => L₁.strength i j s)
    (h₂ : Switched fun s i j => L₂.strength i j s) : Switched fun s i j => (pairLasers L₁ L₂).strength i j s := by
  refine (h₁.prodMk h₂).map (u := fun F : (ι₁ → ι₁ → ℂ) × (ι₂ → ι₂ → ℂ) => fun i j : ι₁ × ι₂ => if i.2 = j.2 then F.1 i.1 j.1 else if i.1 = j.1 then F.2 i.2 j.2 else 0) ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  split_ifs <;> fun_prop

section Pair

variable (A₁ A₂ : FlyingAtom) {B : ℝ}

/-- The lasers of a pair are regular. -/
lemma pair_regular (hB : ∀ κ, A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B) (φ₁ φ₂ : ℝ) :
    ∃ C, 0 ≤ C ∧ (pairMirror A₁ A₂).Regular C B ∧ (pairSplit A₁ A₂ φ₁ φ₂).Regular C B := by
  obtain ⟨a1, a1', r1⟩ := beam_regular (P := A₁.mirror) (s₀ := 0) (φ := A₁.χ) A₁.continuous_energy A₁.continuous_mirrorProfile A₁.mirrorProfile_nonneg (B := B)
    (fun v => (hB _).1)
  obtain ⟨a2, a2', r2⟩ := beam_regular (P := A₂.mirror) (s₀ := 0) (φ := A₂.χ) A₂.continuous_energy A₂.continuous_mirrorProfile A₂.mirrorProfile_nonneg (B := B)
    (fun v => (hB _).2.2.1)
  obtain ⟨a3, a3', r3⟩ := beam_regular (P := A₁.split) (s₀ := A₁.mirror.duration + A₁.delay) (φ := φ₁ + A₁.freq * A₁.delay) A₁.continuous_energy A₁.continuous_splitProfile
    A₁.splitProfile_nonneg (B := B) (fun v => (hB _).2.1)
  obtain ⟨a4, a4', r4⟩ := beam_regular (P := A₂.split) (s₀ := A₂.mirror.duration + A₂.delay) (φ := φ₂ + A₂.freq * A₂.delay) A₂.continuous_energy A₂.continuous_splitProfile
    A₂.splitProfile_nonneg (B := B) (fun v => (hB _).2.2.2)
  have M0 : 0 ≤ a1 + a2 + a3 + a4 := by positivity
  exact ⟨_, M0, pairLasers_regular M0 (r1.mono (by linarith) le_rfl) (r2.mono (by linarith) le_rfl), pairLasers_regular M0 (r3.mono (by linarith) le_rfl) (r4.mono (by linarith) le_rfl)⟩

/-- **Every pair has a flight through the beams**, for any amplitudes at the start of the mirror pulses. -/
theorem exists_pairFlight (hB : ∀ κ, A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B)
    (t : ℝ) {σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) (φ₁ φ₂ : ℝ) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    ∃ a b, PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b ∧ a 0 = x := by
  obtain ⟨C, -, R1, R2⟩ := pair_regular A₁ A₂ hB φ₁ φ₂
  obtain ⟨a, ha, a0⟩ := solvable R1 (switched_pair (switched_beam _ _ _ _ _) (switched_beam _ _ _ _ _)) t hσ x
  obtain ⟨b, hb, b0⟩ := solvable R2 (switched_pair (switched_beam _ _ _ _ _) (switched_beam _ _ _ _ _)) (2 * t) hρ
    (fun n => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy n κ))) (a σ n))
  exact ⟨a, b, ⟨ha, hb, fun n => congrFun b0 n⟩, a0⟩

variable {A₁ A₂} in
/-- **It has only one**: the amplitudes at the start fix the amplitudes at all times of the pulses. -/
theorem PairFlight.unique (hB : ∀ κ, A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B)
    {t σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} (hσ : 0 ≤ σ) {a b a' b' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b)
    (h' : PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a' b') (h0 : a 0 = a' 0) : (∀ s ∈ Icc 0 σ, a s = a' s) ∧ ∀ s ∈ Icc ρ₀ ρ₁, b s = b' s := by
  obtain ⟨C, C0, R1, R2⟩ := pair_regular A₁ A₂ hB φ₁ φ₂
  have k := h.mirror.unique R1 C0 h'.mirror h0
  refine ⟨k, h.split.unique R2 C0 h'.split (funext fun n => ?_)⟩
  rw [h.flight, h'.flight, k σ ⟨hσ, le_rfl⟩]

end Pair

end PhyslibColdAtoms.Scattering
