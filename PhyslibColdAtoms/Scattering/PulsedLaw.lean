/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CrossedCollision

/-!
# The momenta of both atoms after the pulses

## Overview

The pulses act on each atom by itself. They mix its momenta `p + κ` and `p' + κ` for `κ` in some region, and leave every other momentum as
it is. The missed parts of an atom end up in two other places (`Branches`), and the counts of the three places add up. So the wave of the pair after the pulses is
known at all momenta and places, and with it where each atom is found, also when its partner is not among the selected ones.

## Key results

* `afterPulses`, `lintegral_afterPulses` : the pulses of one atom at all its momenta; **they keep the number of atoms**.
* `pairAfter`, `afterDensity`, `lintegral_pairAfter`, `momentumLaw` : the pair after the pulses, and the distribution of its two momenta.
* `law_outcome` : the four outcomes in the selected momenta.
* `trueShare_eq`, `accidentalShare_pairAfter` : **neither the number of selected pairs nor the one of accidental coincidences depends on
  the pulses**.
* `exists_joint_version` : a family of waves that is continuous in the mean square has a version that can be measured in both variables.

## Hypotheses

A laser couples each momentum of an atom to one other momentum, and the two selected regions of an atom don't overlap (`Apart`). Parts of an atom in different places
don't interfere.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bell
open scoped ENNReal Topology

/-! ## A. The pulses on all momenta of one atom -/

/-- **What the pulses do to the wave of one atom at all its momenta**, for each place `m` of the atom at the end. An atom in `p + κ` or `p' + κ` with `κ` in the set
`A` meets the pulses `U κ`, and every other momentum stays as it is, in the place `0`. -/
noncomputable def afterPulses (U : Space3 → Branches) (p p' : Space3) (A : Set Space3) (f : Space3 → ℂ) (m : Fin 3) (k : Space3) : ℂ :=
  open Classical in
  if k - p ∈ A then U (k - p) m 0 0 * f k + U (k - p) m 0 1 * f (p' + (k - p))
  else if k - p' ∈ A then U (k - p') m 1 0 * f (p + (k - p')) + U (k - p') m 1 1 * f k else if m = 0 then f k else 0

section One

variable {U : Space3 → Branches} {p p' : Space3} {A : Set Space3}

lemma afterPulses_first (f : Space3 → ℂ) (m : Fin 3) {κ : Space3} (hκ : κ ∈ A) :
    afterPulses U p p' A f m (p + κ) = U κ m 0 0 * f (p + κ) + U κ m 0 1 * f (p' + κ) := by
  have h : p + κ - p = κ := add_sub_cancel_left _ _
  rw [afterPulses, ite_eq_left (by rwa [h]), h]

/-- The two selected regions of momenta don't overlap. -/
def Apart (p p' : Space3) (A : Set Space3) : Prop := ∀ κ ∈ A, p' + κ - p ∉ A

lemma afterPulses_second (hA : Apart p p' A) (f : Space3 → ℂ) (m : Fin 3) {κ : Space3} (hκ : κ ∈ A) :
    afterPulses U p p' A f m (p' + κ) = U κ m 1 0 * f (p + κ) + U κ m 1 1 * f (p' + κ) := by
  have h : p' + κ - p' = κ := add_sub_cancel_left _ _
  rw [afterPulses, ite_eq_right (hA κ hκ), ite_eq_left (by rwa [h]), h]

lemma enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The pulses keep the number of atoms of the two momenta together, all places counted. -/
lemma enorm_sq_complete {V : Branches} (hV : V.Complete) (a b : ℂ) :
    (∑ m, ‖V m 0 0 * a + V m 0 1 * b‖ₑ ^ 2) + ∑ m, ‖V m 1 0 * a + V m 1 1 * b‖ₑ ^ 2 = ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 := by
  have h : (∑ m, ‖V m 0 0 * a + V m 0 1 * b‖ ^ 2) + ∑ m, ‖V m 1 0 * a + V m 1 1 * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    obtain ⟨a1, a2, a4⟩ := hV
    have h := congrArg Complex.re (congrArg (fun z => starRingEnd ℂ a * b * z) a4)
    simp only [← Complex.normSq_eq_norm_sq, normSq_two, Complex.normSq_mul, mul_zero, Complex.zero_re, Finset.mul_sum, Complex.re_sum] at h ⊢
    have e : ∀ m, (starRingEnd ℂ a * b * (starRingEnd ℂ (V m 0 0) * V m 0 1 + starRingEnd ℂ (V m 1 0) * V m 1 1)).re =
        (starRingEnd ℂ (V m 0 0 * a) * (V m 0 1 * b)).re + (starRingEnd ℂ (V m 1 0 * a) * (V m 1 1 * b)).re := fun m => by
      rw [← Complex.add_re]; congr 1; simp only [map_mul]; ring
    simp only [e] at h
    simp only [Fin.sum_univ_three] at h a1 a2 ⊢
    linear_combination 2 * h + Complex.normSq a * a1 + Complex.normSq b * a2
  simp only [enorm_sq_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h]

lemma measurable_afterPulses {Λ : Type*} [MeasurableSpace Λ] (mU : ∀ m i j, Measurable fun κ => U κ m i j) (mA : MeasurableSet A) {f : Λ → Space3 → ℂ}
    (hf : Measurable (Function.uncurry f)) (m : Fin 3) : Measurable (Function.uncurry fun a => afterPulses U p p' A (f a) m) := by
  have m1 : Measurable fun y : Λ × Space3 => f y.1 (p' + (y.2 - p)) := hf.comp (by fun_prop : Measurable fun y : Λ × Space3 => (y.1, p' + (y.2 - p)))
  have m2 : Measurable fun y : Λ × Space3 => f y.1 (p + (y.2 - p')) := hf.comp (by fun_prop : Measurable fun y : Λ × Space3 => (y.1, p + (y.2 - p')))
  have m3 : Measurable fun y : Λ × Space3 => f y.1 y.2 := hf
  have u : ∀ (r : Space3) i j, Measurable fun y : Λ × Space3 => U (y.2 - r) m i j := fun r i j => (mU m i j).comp (by fun_prop)
  refine Measurable.ite (mA.preimage (by fun_prop : Measurable fun y : Λ × Space3 => y.2 - p)) (((u p 0 0).mul m3).add ((u p 0 1).mul m1)) ?_
  exact Measurable.ite (mA.preimage (by fun_prop : Measurable fun y : Λ × Space3 => y.2 - p')) (((u p' 1 0).mul m2).add ((u p' 1 1).mul m3))
    (Measurable.ite (MeasurableSet.const _) m3 measurable_const)

/-- **The pulses keep the number of atoms**, all momenta and places together. -/
theorem lintegral_afterPulses (hU : ∀ κ, (U κ).Complete) (mU : ∀ m i j, Measurable fun κ => U κ m i j)
    (mA : MeasurableSet A) (hA : Apart p p' A) {f : Space3 → ℂ} (hf : Measurable f) :
    ∫⁻ k, ∑ m, ‖afterPulses U p p' A f m k‖ₑ ^ 2 = ∫⁻ k, ‖f k‖ₑ ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S : Space3 → Set Space3, S = fun r => (fun k => k - r) ⁻¹' A := ⟨_, rfl⟩
  have mS : ∀ r, MeasurableSet (S r) := fun r => by rw [hS]; exact mA.preimage (by fun_prop)
  have sh : ∀ (r : Space3) (g : Space3 → ℝ≥0∞), ∫⁻ k in S r, g k = ∫⁻ κ in A, g (r + κ) := fun r g => by
    have e := (measurePreserving_add_left (volume : Measure Space3) r).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft r) g (S r)
    rw [← e, hS]; congr 2; ext κ; simp
  have dis : Disjoint (S p) (S p') := by
    rw [Set.disjoint_left, hS]
    intro k h1 h2
    refine hA _ h2 ?_
    simpa using h1
  have split : ∀ g : Space3 → ℝ≥0∞, ∫⁻ k, g k = (∫⁻ k in S p, g k) + (∫⁻ k in S p', g k) + ∫⁻ k in (S p ∪ S p')ᶜ, g k := fun g => by
    rw [← lintegral_union (mS p') dis, lintegral_add_compl _ ((mS p).union (mS p'))]
  have mf : ∀ r : Space3, Measurable fun κ => ‖f (r + κ)‖ₑ ^ 2 := fun r => (hf.comp (by fun_prop)).eNorm.pow_const 2
  rw [split, split fun k => ‖f k‖ₑ ^ 2, sh, sh, sh, sh]
  congr 1
  · have m0 : Measurable fun κ => ∑ m, ‖U κ m 0 0 * f (p + κ) + U κ m 0 1 * f (p' + κ)‖ₑ ^ 2 := Finset.measurable_sum _ fun m _ =>
      (((mU m 0 0).mul (hf.comp (by fun_prop))).add ((mU m 0 1).mul (hf.comp (by fun_prop)))).eNorm.pow_const 2
    have e1 : ∫⁻ κ in A, ∑ m, ‖afterPulses U p p' A f m (p + κ)‖ₑ ^ 2 = ∫⁻ κ in A, ∑ m, ‖U κ m 0 0 * f (p + κ) + U κ m 0 1 * f (p' + κ)‖ₑ ^ 2 :=
      setLIntegral_congr_fun mA fun κ hκ => Finset.sum_congr rfl fun m _ => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) (afterPulses_first f m hκ)
    have e2 : ∫⁻ κ in A, ∑ m, ‖afterPulses U p p' A f m (p' + κ)‖ₑ ^ 2 = ∫⁻ κ in A, ∑ m, ‖U κ m 1 0 * f (p + κ) + U κ m 1 1 * f (p' + κ)‖ₑ ^ 2 :=
      setLIntegral_congr_fun mA fun κ hκ => Finset.sum_congr rfl fun m _ => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) (afterPulses_second hA f m hκ)
    rw [← lintegral_add_left (mf p), e1, e2, ← lintegral_add_left m0]
    exact lintegral_congr fun κ => enorm_sq_complete (hU κ) _ _
  · refine setLIntegral_congr_fun ((mS p).union (mS p')).compl fun k hk => ?_
    rw [Set.mem_compl_iff, Set.mem_union, not_or, hS] at hk
    simp only [afterPulses, ite_eq_right (show k - p ∉ A from hk.1), ite_eq_right (show k - p' ∉ A from hk.2)]
    simp [Fin.sum_univ_three]

end One

/-! ## B. A family of waves as one function -/

/-- **A family of waves that is continuous in the mean square has a version that can be measured in both variables together.** -/
theorem exists_joint_version {F : Space3 → SquareIntegrable} (hF : Continuous F) :
    ∃ G : Space3 → Space3 → ℂ, Measurable (Function.uncurry G) ∧ ∀ P, G P =ᵐ[volume] F P := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Space3
  obtain ⟨u, hu⟩ : ∃ u : ℕ → SquareIntegrable, u = fun i => F (d i) := ⟨_, rfl⟩
  have ex : ∀ (n : ℕ) (P : Space3), ∃ i, dist (F P) (u i) < (1 / 2) ^ n := fun n P => by
    obtain ⟨i, hi⟩ := hd.exists_mem_open (isOpen_lt (continuous_const.dist hF) continuous_const : IsOpen {P' | dist (F P) (F P') < (1 / 2) ^ n})
      ⟨P, by rw [mem_ofPred_eq, dist_self]; positivity⟩
    exact ⟨i, by rw [hu]; exact hi⟩
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ → Space3 → ℕ, N = fun n P => Nat.find (ex n P) := ⟨_, rfl⟩
  have N1 : ∀ n P, dist (F P) (u (N n P)) < (1 / 2) ^ n := fun n P => by rw [hN]; exact Nat.find_spec (ex n P)
  have mN : ∀ n, Measurable (N n) := fun n => by
    rw [hN]
    exact measurable_find _ fun i => (isOpen_lt (hF.dist continuous_const) continuous_const).measurableSet
  have mu : ∀ i, Measurable (u i : Space3 → ℂ) := fun i => (Lp.stronglyMeasurable (u i)).measurable
  have mg : ∀ n, Measurable fun y : Space3 × Space3 => (u (N n y.1) : Space3 → ℂ) y.2 := fun n =>
    (measurable_from_prod_countable_right (f := fun q : ℕ × Space3 => (u q.1 : Space3 → ℂ) q.2) mu).comp ((mN n).prodMap measurable_id)
  refine ⟨fun P K => limUnder atTop fun n => (u (N n P) : Space3 → ℂ) K,
    (StronglyMeasurable.limUnder (l := atTop) fun n => (mg n).stronglyMeasurable).measurable, fun P => ?_⟩
  have h1 : ∀ n, ∫⁻ K, ‖(F P : Space3 → ℂ) K - (u (N n P) : Space3 → ℂ) K‖ₑ ^ 2 ≤ ENNReal.ofReal ((1 / 4) ^ n) := fun n => by
    have e1 : ∫⁻ K, ‖(F P : Space3 → ℂ) K - (u (N n P) : Space3 → ℂ) K‖ₑ ^ 2 = ENNReal.ofReal (‖F P - u (N n P)‖ ^ 2) := by
      have i1 : Integrable fun K => ‖(F P - u (N n P) : SquareIntegrable) K‖ ^ 2 := (Lp.memLp (F P - u (N n P))).integrable_norm_pow two_ne_zero
      rw [norm_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F P) (u (N n P))] with K hK
      rw [hK, Pi.sub_apply, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [e1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := N1 n P
    rw [dist_eq_norm] at h2
    calc ‖F P - u (N n P)‖ ^ 2 ≤ ((1 / 2) ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2.le 2
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have m1 : ∀ n, Measurable fun K => ‖(F P : Space3 → ℂ) K - (u (N n P) : Space3 → ℂ) K‖ₑ ^ 2 := fun n =>
    ((Lp.stronglyMeasurable (F P)).measurable.sub (mu _)).eNorm.pow_const 2
  have h3 : ∫⁻ K, ∑' n, ‖(F P : Space3 → ℂ) K - (u (N n P) : Space3 → ℂ) K‖ₑ ^ 2 ≠ ⊤ := by
    rw [lintegral_tsum fun n => (m1 n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum m1) h3] with K hK
  have h4 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hK.ne
  refine Tendsto.limUnder_eq ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h5 : Tendsto (fun n => ‖(F P : Space3 → ℂ) K - (u (N n P) : Space3 → ℂ) K‖ ^ 2) atTop (𝓝 0) := by
    have h6 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
    simpa [Function.comp_def, ENNReal.toReal_pow] using h6
  have h7 := h5.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h7
  simpa only [norm_sub_rev] using h7


/-! ## C. The pair after the pulses of both atoms -/

/-- The wave of a pair after the pulses `U` of the first and `V` of the second atom, in the momenta of both, with the first atom in the place `m` and the second
in the place `l`. The first atom is near `p` or `p'`, the second near `-p` or `-p'`. -/
noncomputable def pairAfter (U V : Space3 → Branches) (p p' : Space3) (A B : Set Space3) (Φ : Space3 → Space3 → ℂ) (m l : Fin 3)
    (k₁ k₂ : Space3) : ℂ := afterPulses U p p' A (fun a => afterPulses V (-p) (-p') B (Φ a) l k₂) m k₁

/-- The density of the momenta of both atoms for the wave `Φ`. -/
noncomputable def density (Φ : Space3 → Space3 → ℂ) (k₁ k₂ : Space3) : ℝ≥0∞ := ‖Φ k₁ k₂‖ₑ ^ 2

/-- **The density of the momenta after the pulses**, wherever the atoms are. -/
noncomputable def afterDensity (U V : Space3 → Branches) (p p' : Space3) (A B : Set Space3) (Φ : Space3 → Space3 → ℂ) (k₁ k₂ : Space3) : ℝ≥0∞ :=
  ∑ m, ∑ l, ‖pairAfter U V p p' A B Φ m l k₁ k₂‖ₑ ^ 2

/-- **Where the two atoms of a pair are found**, if the density of their two momenta is `d`. -/
noncomputable def momentumLaw (d : Space3 → Space3 → ℝ≥0∞) : Measure (Space3 × Space3) :=
  (∫⁻ y : Space3 × Space3, d y.1 y.2)⁻¹ • (volume : Measure (Space3 × Space3)).withDensity fun y => d y.1 y.2

/-- The two momenta `p`, `p'`. -/
def site (p p' : Space3) : Fin 2 → Space3 := ![p, p']

/-- The first atom comes out near `p` (`i = 0`) or `p'` (`i = 1`), the second near `-p` or `-p'`, with offsets in `D`. -/
def outcomeSet (p p' : Space3) (D : Set (Space3 × Space3)) (i j : Fin 2) : Set (Space3 × Space3) :=
  {y | (y.1 - site p p' i, y.2 + site p p' j) ∈ D}

lemma measurableSet_outcome (p p' : Space3) {D : Set (Space3 × Space3)} (hD : MeasurableSet D) (i j : Fin 2) :
    MeasurableSet (outcomeSet p p' D i j) :=
  hD.preimage (by fun_prop : Measurable fun y : Space3 × Space3 => (y.1 - site p p' i, y.2 + site p p' j))

lemma setLIntegral_outcome (p p' : Space3) (D : Set (Space3 × Space3)) (i j : Fin 2) (g : Space3 × Space3 → ℝ≥0∞) :
    ∫⁻ y in outcomeSet p p' D i j, g y = ∫⁻ κ in D, g (site p p' i + κ.1, -site p p' j + κ.2) := by
  have e := ((measurePreserving_add_left (volume : Measure Space3) (site p p' i)).prod
    (measurePreserving_add_left (volume : Measure Space3) (-site p p' j))).setLIntegral_comp_preimage_emb
    ((measurableEmbedding_addLeft _).prodMap (measurableEmbedding_addLeft _)) g (outcomeSet p p' D i j)
  simp only [← Measure.volume_eq_prod, Prod.map] at e
  rw [← e]
  congr 2
  ext κ; simp [outcomeSet]

/-- The chance of one outcome. -/
lemma law_set (p p' : Space3) {D : Set (Space3 × Space3)} (mD : MeasurableSet D) (d : Space3 → Space3 → ℝ≥0∞) (i j : Fin 2) :
    momentumLaw d (outcomeSet p p' D i j) = (∫⁻ y : Space3 × Space3, d y.1 y.2)⁻¹ *
      ∫⁻ κ in D, d (site p p' i + κ.1) (-site p p' j + κ.2) := by
  rw [momentumLaw, smul_apply, withDensity_apply _ (measurableSet_outcome p p' mD i j), setLIntegral_outcome, smul_eq_mul]

lemma isProbabilityMeasure_law {d : Space3 → Space3 → ℝ≥0∞} (h0 : ∫⁻ y : Space3 × Space3, d y.1 y.2 ≠ 0)
    (h1 : ∫⁻ y : Space3 × Space3, d y.1 y.2 ≠ ⊤) : IsProbabilityMeasure (momentumLaw d) := ⟨by
  rw [momentumLaw, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩

lemma measurable_density {Φ : Space3 → Space3 → ℂ} (mΦ : Measurable (Function.uncurry Φ)) : Measurable (Function.uncurry (density Φ)) := mΦ.eNorm.pow_const 2

section Law

variable {U V : Space3 → Branches} {p p' : Space3} {A B : Set Space3} {Φ : Space3 → Space3 → ℂ}
  (hU : ∀ κ, (U κ).Complete) (hV : ∀ κ, (V κ).Complete)
  (mU : ∀ m i j, Measurable fun κ => U κ m i j) (mV : ∀ m i j, Measurable fun κ => V κ m i j) (mA : MeasurableSet A) (mB : MeasurableSet B)
  (hA : Apart p p' A) (hB : Apart (-p) (-p') B) (mΦ : Measurable (Function.uncurry Φ))

include mV mB mΦ in
lemma measurable_second (l : Fin 3) : Measurable (Function.uncurry fun k₂ a => afterPulses V (-p) (-p') B (Φ a) l k₂) :=
  (measurable_afterPulses mV mB mΦ l).comp measurable_swap

include mU mA mV mB mΦ in
lemma measurable_pairAfter (m l : Fin 3) : Measurable (Function.uncurry (pairAfter U V p p' A B Φ m l)) :=
  (measurable_afterPulses mU mA (measurable_second mV mB mΦ l) m).comp measurable_swap

include mU mA mV mB mΦ in
lemma measurable_afterDensity : Measurable (Function.uncurry (afterDensity U V p p' A B Φ)) := by
  change Measurable fun y : Space3 × Space3 => ∑ m, ∑ l, ‖pairAfter U V p p' A B Φ m l y.1 y.2‖ₑ ^ 2
  exact Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun l _ => (measurable_pairAfter mU mV mA mB mΦ m l).eNorm.pow_const 2

include hU mU mA hA mV mB mΦ in
/-- The second atom alone: the pulses of the first one don't show. -/
lemma lintegral_first (k₂ : Space3) : ∫⁻ k₁, afterDensity U V p p' A B Φ k₁ k₂ = ∫⁻ k₁, ∑ l, ‖afterPulses V (-p) (-p') B (Φ k₁) l k₂‖ₑ ^ 2 := by
  have m1 : ∀ m l, Measurable fun k₁ => ‖pairAfter U V p p' A B Φ m l k₁ k₂‖ₑ ^ 2 := fun m l =>
    ((measurable_pairAfter mU mV mA mB mΦ m l).comp (by fun_prop : Measurable fun a : Space3 => (a, k₂))).eNorm.pow_const 2
  have m2 : ∀ l, Measurable fun k₁ => afterPulses V (-p) (-p') B (Φ k₁) l k₂ := fun l =>
    (measurable_second mV mB mΦ l).comp (by fun_prop : Measurable fun a : Space3 => (k₂, a))
  simp only [afterDensity]
  rw [lintegral_congr fun k₁ => Finset.sum_comm, lintegral_finsetSum _ fun l _ => Finset.measurable_sum _ fun m _ => m1 m l,
    lintegral_finsetSum _ fun l _ => (m2 l).eNorm.pow_const 2]
  exact Finset.sum_congr rfl fun l _ => lintegral_afterPulses hU mU mA hA (m2 l)

include hU hV mU mV mA mB hA hB mΦ in
/-- The pulses keep the number of pairs. -/
lemma lintegral_pairAfter : ∫⁻ y : Space3 × Space3, afterDensity U V p p' A B Φ y.1 y.2 = ∫⁻ y : Space3 × Space3, density Φ y.1 y.2 := by
  have m1 : Measurable fun y : Space3 × Space3 => afterDensity U V p p' A B Φ y.1 y.2 := measurable_afterDensity mU mV mA mB mΦ
  have m2 : Measurable fun y : Space3 × Space3 => ∑ l, ‖afterPulses V (-p) (-p') B (Φ y.1) l y.2‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun l _ => (measurable_afterPulses mV mB mΦ l).eNorm.pow_const 2
  have m3 : Measurable fun y : Space3 × Space3 => density Φ y.1 y.2 := measurable_density mΦ
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ m1.aemeasurable, lintegral_congr fun k₂ => lintegral_first hU mU mV mA mB hA mΦ k₂,
    ← lintegral_prod_symm _ m2.aemeasurable, lintegral_prod _ m2.aemeasurable, lintegral_prod _ m3.aemeasurable]
  exact lintegral_congr fun k₁ => lintegral_afterPulses hV mV mB hB (mΦ.comp (by fun_prop : Measurable fun b : Space3 => (k₁, b)))

/-- The density near one of the four combinations of momenta, in terms of the four amplitudes before the pulses. -/
lemma afterDensity_site (hA : Apart p p' A) (hB : Apart (-p) (-p') B) {κ₁ κ₂ : Space3} (h₁ : κ₁ ∈ A) (h₂ : κ₂ ∈ B) (i j : Fin 2) :
    afterDensity U V p p' A B Φ (site p p' i + κ₁) (-site p p' j + κ₂) = ENNReal.ofReal (branchProb (U κ₁) (V κ₂)
      (fourPair (Φ (p + κ₁) (-p + κ₂)) (Φ (p + κ₁) (-p' + κ₂)) (Φ (p' + κ₁) (-p + κ₂)) (Φ (p' + κ₁) (-p' + κ₂))) i j) := by
  have pos : ∀ (S T : Matrix (Fin 2) (Fin 2) ℂ) ψ i j, 0 ≤ outProb S T ψ i j := fun _ _ _ _ _ => Complex.normSq_nonneg _
  rw [branchProb, ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pos _ _ _ _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => pos _ _ _ _ _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [enorm_sq_eq, outProb_fourPair, Complex.normSq_eq_norm_sq]
  congr 3
  fin_cases i <;> fin_cases j <;>
    simp only [pairAfter, site, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      afterPulses_first _ _ h₁, afterPulses_second hA _ _ h₁, afterPulses_first _ _ h₂, afterPulses_second hB _ _ h₂] <;> ring

end Law
/-! ## D. The accidental coincidences don't know the laser phases -/

/-- The first atom alone: how often it is found at each momentum. -/
noncomputable def aloneFirst (d : Space3 → Space3 → ℝ≥0∞) (k₁ : Space3) : ℝ≥0∞ := ∫⁻ k₂, d k₁ k₂

/-- The second atom alone. -/
noncomputable def aloneSecond (d : Space3 → Space3 → ℝ≥0∞) (k₂ : Space3) : ℝ≥0∞ := ∫⁻ k₁, d k₁ k₂

/-- The chance that the two atoms of one pair are found in one of the four combinations. -/
noncomputable def trueShare (d : Space3 → Space3 → ℝ≥0∞) (p p' : Space3) (D : Set (Space3 × Space3)) : ℝ≥0∞ :=
  ∑ i, ∑ j, momentumLaw d (outcomeSet p p' D i j)

/-- The same chance for two atoms of different pairs. -/
noncomputable def accidentalShare (d : Space3 → Space3 → ℝ≥0∞) (p p' : Space3) (D : Set (Space3 × Space3)) : ℝ≥0∞ :=
  ∑ i, ∑ j, ((momentumLaw d).fst.prod (momentumLaw d).snd) (outcomeSet p p' D i j)

section Alone

variable {d : Space3 → Space3 → ℝ≥0∞} (md : Measurable (Function.uncurry d))
include md

lemma measurable_alone : Measurable (aloneFirst d) ∧ Measurable (aloneSecond d) :=
  have m : Measurable (Function.uncurry fun k₁ k₂ => d k₁ k₂) := md
  ⟨m.lintegral_prod_right, m.lintegral_prod_left⟩

lemma fst_law : (momentumLaw d).fst = (∫⁻ y : Space3 × Space3, d y.1 y.2)⁻¹ • volume.withDensity (aloneFirst d) := by
  have m : Measurable fun y : Space3 × Space3 => d y.1 y.2 := md
  ext s hs
  rw [Measure.fst_apply hs, momentumLaw, smul_apply, smul_apply, withDensity_apply _ hs, withDensity_apply _ (measurable_fst hs)]
  congr 1
  rw [← Set.prod_univ, Measure.volume_eq_prod, setLIntegral_prod _ m.aemeasurable]
  simp only [Measure.restrict_univ, aloneFirst]

lemma snd_law : (momentumLaw d).snd = (∫⁻ y : Space3 × Space3, d y.1 y.2)⁻¹ • volume.withDensity (aloneSecond d) := by
  have m : Measurable fun y : Space3 × Space3 => d y.1 y.2 := md
  ext s hs
  rw [Measure.snd_apply hs, momentumLaw, smul_apply, smul_apply, withDensity_apply _ hs, withDensity_apply _ (measurable_snd hs)]
  congr 1
  rw [← Set.univ_prod, Measure.volume_eq_prod, setLIntegral_prod_symm _ m.aemeasurable]
  simp only [Measure.restrict_univ, aloneSecond]

lemma accidentalShare_eq (p p' : Space3) {D : Set (Space3 × Space3)} (mD : MeasurableSet D) :
    accidentalShare d p p' D = (∫⁻ y : Space3 × Space3, d y.1 y.2)⁻¹ * ((∫⁻ y : Space3 × Space3, d y.1 y.2)⁻¹ *
      ∫⁻ κ in D, (∑ i, aloneFirst d (site p p' i + κ.1)) * ∑ j, aloneSecond d (-site p p' j + κ.2)) := by
  obtain ⟨m1, m2⟩ := measurable_alone md
  have m3 : ∀ i, Measurable fun κ : Space3 × Space3 => aloneFirst d (site p p' i + κ.1) := fun i => m1.comp (by fun_prop)
  have m4 : ∀ j, Measurable fun κ : Space3 × Space3 => aloneSecond d (-site p p' j + κ.2) := fun j => m2.comp (by fun_prop)
  have one : ∀ i j, ((momentumLaw d).fst.prod (momentumLaw d).snd) (outcomeSet p p' D i j) = (∫⁻ y : Space3 × Space3, d y.1 y.2)⁻¹ *
      ((∫⁻ y : Space3 × Space3, d y.1 y.2)⁻¹ * ∫⁻ κ in D, aloneFirst d (site p p' i + κ.1) * aloneSecond d (-site p p' j + κ.2)) := fun i j => by
    rw [fst_law md, snd_law md, Measure.prod_smul_left, Measure.prod_smul_right, prod_withDensity m1 m2, smul_apply, smul_apply,
      withDensity_apply _ (measurableSet_outcome p p' mD i j), ← Measure.volume_eq_prod, setLIntegral_outcome]
    rfl
  simp only [accidentalShare, one, ← Finset.mul_sum]
  congr 2
  simp only [Finset.sum_mul_sum]
  have m5 : ∀ i j, Measurable fun κ : Space3 × Space3 => aloneFirst d (site p p' i + κ.1) * aloneSecond d (-site p p' j + κ.2) :=
    fun i j => (m3 i).mul (m4 j)
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => m5 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => m5 i j]

end Alone

/-- The pulses keep the number of atoms of two waves together. -/
lemma lintegral_mix {V : Branches} (hV : V.Complete) {f g : Space3 → ℂ} (hf : Measurable f)
    (hg : Measurable g) : (∫⁻ k, ∑ m, ‖V m 0 0 * f k + V m 0 1 * g k‖ₑ ^ 2) + ∫⁻ k, ∑ m, ‖V m 1 0 * f k + V m 1 1 * g k‖ₑ ^ 2 =
      (∫⁻ k, ‖f k‖ₑ ^ 2) + ∫⁻ k, ‖g k‖ₑ ^ 2 := by
  have m : Measurable fun k => ∑ m, ‖V m 0 0 * f k + V m 0 1 * g k‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun m _ => ((hf.const_mul _).add (hg.const_mul _)).eNorm.pow_const 2
  rw [← lintegral_add_left m, ← lintegral_add_left (hf.eNorm.pow_const 2)]
  exact lintegral_congr fun k => enorm_sq_complete hV _ _

section Free

variable {U V : Space3 → Branches} {p p' : Space3} {A B : Set Space3} {Φ : Space3 → Space3 → ℂ}
  (hU : ∀ κ, (U κ).Complete) (hV : ∀ κ, (V κ).Complete)
  (mU : ∀ m i j, Measurable fun κ => U κ m i j) (mV : ∀ m i j, Measurable fun κ => V κ m i j) (mA : MeasurableSet A) (mB : MeasurableSet B)
  (hA : Apart p p' A) (hB : Apart (-p) (-p') B) (mΦ : Measurable (Function.uncurry Φ))
include hU hV mU mV mA mB hA hB mΦ

omit hB mU mA in
lemma sum_aloneFirst (hB : Apart (-p) (-p') B) {κ : Space3} (hκ : κ ∈ A) :
    ∑ i, aloneFirst (afterDensity U V p p' A B Φ) (site p p' i + κ) = ∑ i, aloneFirst (density Φ) (site p p' i + κ) := by
  have m : ∀ (a : Space3) l, Measurable (afterPulses V (-p) (-p') B (Φ a) l) := fun a l =>
    (measurable_afterPulses mV mB mΦ l).comp (by fun_prop : Measurable fun b : Space3 => (a, b))
  have k : ∀ a : Space3, ∑ l, ∫⁻ k₂, ‖afterPulses V (-p) (-p') B (Φ a) l k₂‖ₑ ^ 2 = aloneFirst (density Φ) a := fun a => by
    rw [← lintegral_finsetSum _ fun l _ => (m a l).eNorm.pow_const 2]
    exact lintegral_afterPulses hV mV mB hB (mΦ.comp (by fun_prop : Measurable fun b : Space3 => (a, b)))
  have e : ∀ i, ∫⁻ k₂, ∑ m, ∑ l, ‖U κ m i 0 * afterPulses V (-p) (-p') B (Φ (p + κ)) l k₂ + U κ m i 1 * afterPulses V (-p) (-p') B (Φ (p' + κ)) l k₂‖ₑ ^ 2 =
      ∑ l, ∫⁻ k₂, ∑ m, ‖U κ m i 0 * afterPulses V (-p) (-p') B (Φ (p + κ)) l k₂ + U κ m i 1 * afterPulses V (-p) (-p') B (Φ (p' + κ)) l k₂‖ₑ ^ 2 := fun i => by
    rw [lintegral_congr fun k₂ => Finset.sum_comm]
    exact lintegral_finsetSum _ fun l _ => Finset.measurable_sum _ fun n _ => (((m _ l).const_mul _).add ((m _ l).const_mul _)).eNorm.pow_const 2
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [site, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← k, ← k, ← Finset.sum_add_distrib]
  simp only [aloneFirst, afterDensity, pairAfter, afterPulses_first _ _ hκ, afterPulses_second hA _ _ hκ, e]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => lintegral_mix (hU κ) (m _ l) (m _ l)

lemma sum_aloneSecond {κ : Space3} (hκ : κ ∈ B) :
    ∑ j, aloneSecond (afterDensity U V p p' A B Φ) (-site p p' j + κ) = ∑ j, aloneSecond (density Φ) (-site p p' j + κ) := by
  have m : ∀ b : Space3, Measurable fun a => Φ a b := fun b => mΦ.comp (by fun_prop : Measurable fun a : Space3 => (a, b))
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [aloneSecond, lintegral_first hU mU mV mA mB hA mΦ, site, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, afterPulses_first _ _ hκ, afterPulses_second hB _ _ hκ, density]
  exact lintegral_mix (hV κ) (m _) (m _)

/-- **The accidental coincidences don't depend on the pulses.** -/
theorem accidentalShare_pairAfter {D : Set (Space3 × Space3)} (mD : MeasurableSet D)
    (hD : D ⊆ A ×ˢ B) : accidentalShare (afterDensity U V p p' A B Φ) p p' D = accidentalShare (density Φ) p p' D := by
  have eN := lintegral_pairAfter hU hV mU mV mA mB hA hB mΦ
  rw [accidentalShare_eq (measurable_afterDensity mU mV mA mB mΦ) p p' mD, accidentalShare_eq (measurable_density mΦ) p p' mD, eN]
  congr 2
  refine setLIntegral_congr_fun mD fun κ hκ => ?_
  rw [sum_aloneFirst hU hV mV mB hA mΦ hB (hD hκ).1, sum_aloneSecond hU hV mU mV mA mB hA hB mΦ (hD hκ).2]

/-- The probability of one outcome. -/
lemma law_outcome {D : Set (Space3 × Space3)} (mD : MeasurableSet D) (hD : D ⊆ A ×ˢ B) (i j : Fin 2) :
    momentumLaw (afterDensity U V p p' A B Φ) (outcomeSet p p' D i j) = (∫⁻ y : Space3 × Space3, density Φ y.1 y.2)⁻¹ *
      ∫⁻ κ in D, ENNReal.ofReal (branchProb (U κ.1) (V κ.2) (fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2)) (Φ (p' + κ.1) (-p + κ.2))
        (Φ (p' + κ.1) (-p' + κ.2))) i j) := by
  rw [law_set p p' mD, lintegral_pairAfter hU hV mU mV mA mB hA hB mΦ]
  congr 1
  exact setLIntegral_congr_fun mD fun κ hκ => afterDensity_site hA hB (hD hκ).1 (hD hκ).2 i j

/-- The four outcomes together: their number doesn't depend on the pulses either. -/
lemma trueShare_eq {D : Set (Space3 × Space3)} (mD : MeasurableSet D) (hD : D ⊆ A ×ˢ B) :
    trueShare (afterDensity U V p p' A B Φ) p p' D = (∫⁻ y : Space3 × Space3, density Φ y.1 y.2)⁻¹ *
      ∫⁻ κ in D, ENNReal.ofReal ((‖Φ (p + κ.1) (-p + κ.2)‖ ^ 2 + ‖Φ (p' + κ.1) (-p' + κ.2)‖ ^ 2) +
        (‖Φ (p + κ.1) (-p' + κ.2)‖ ^ 2 + ‖Φ (p' + κ.1) (-p + κ.2)‖ ^ 2)) := by
  have mP : Measurable fun y : Space3 × Space3 => afterDensity U V p p' A B Φ y.1 y.2 := measurable_afterDensity mU mV mA mB mΦ
  have mo : ∀ i j, Measurable fun κ : Space3 × Space3 => afterDensity U V p p' A B Φ (site p p' i + κ.1) (-site p p' j + κ.2) := fun i j => by
    have h : Measurable fun κ : Space3 × Space3 => (site p p' i + κ.1, -site p p' j + κ.2) := by fun_prop
    have := mP.comp h
    simp only [Function.comp_def] at this
    exact this
  simp only [trueShare, law_set p p' mD, lintegral_pairAfter hU hV mU mV mA mB hA hB mΦ, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => mo i j).symm, ← lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => mo i j]
  refine setLIntegral_congr_fun mD fun κ hκ => ?_
  have pos := branchProb_nonneg (U κ.1) (V κ.2) (fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2)) (Φ (p' + κ.1) (-p + κ.2)) (Φ (p' + κ.1) (-p' + κ.2)))
  rw [← sum_branchProb (hU κ.1) (hV κ.2)]
  simp only [afterDensity_site hA hB (hD hκ).1 (hD hκ).2, Fin.sum_univ_two]
  generalize branchProb (U κ.1) (V κ.2) _ = b at pos ⊢
  rw [← ENNReal.ofReal_add (pos _ _) (pos _ _), ← ENNReal.ofReal_add (pos _ _) (pos _ _),
    ← ENNReal.ofReal_add (add_nonneg (pos _ _) (pos _ _)) (add_nonneg (pos _ _) (pos _ _))]
  congr 1; ring

end Free

/-- Without pulses nothing changes. -/
lemma afterDensity_one (p p' : Space3) (A B : Set Space3) (Φ : Space3 → Space3 → ℂ) :
    afterDensity (fun _ => .single 1) (fun _ => .single 1) p p' A B Φ = density Φ := by
  have one : ∀ (p p' : Space3) (A : Set Space3) (f : Space3 → ℂ) m k, afterPulses (fun _ => .single 1) p p' A f m k = if m = 0 then f k else 0 :=
    fun p p' A f m k => by fin_cases m <;> simp [afterPulses, Branches.single]
  funext k₁ k₂
  simp [afterDensity, density, pairAfter, one, Fin.sum_univ_three]

end PhyslibColdAtoms.Scattering
