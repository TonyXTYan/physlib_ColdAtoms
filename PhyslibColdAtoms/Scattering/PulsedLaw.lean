/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CrossedCollision

/-!
# The momenta of both atoms after the pulses

## Overview

The pulses act on each atom by itself. They mix its momenta `p + κ` and `p' + κ` for `κ` in some region, and leave every other momentum as
it is. So the wave of the pair after the pulses is known at all momenta, and with it where each atom is found, also when its partner is
not among the selected ones.

## Key results

* `afterPulses`, `lintegral_afterPulses` : the pulses of one atom at all its momenta; **they keep the number of atoms**.
* `pairAfter`, `lintegral_pairAfter`, `momentumLaw` : the pair after the pulses, and the distribution of its two momenta.
* `law_outcome` : the four outcomes in the selected momenta.
* `trueShare_eq`, `accidentalShare_pairAfter` : **neither the number of selected pairs nor the one of accidental coincidences depends on
  the pulses**.
* `exists_joint_version` : a family of waves that is continuous in the mean square has a version that can be measured in both variables.

## Hypotheses

A laser couples each momentum of an atom to one other momentum, and the two selected regions of an atom don't overlap (`Apart`).
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bell
open scoped ENNReal Topology

/-! ## A. The pulses on all momenta of one atom -/

/-- **What the pulses do to the wave of one atom at all its momenta.** An atom in `p + κ` or `p' + κ` with `κ` in the set `A` meets the
pulses `U κ`, and every other momentum stays as it is. -/
noncomputable def afterPulses (U : Space3 → Matrix (Fin 2) (Fin 2) ℂ) (p p' : Space3) (A : Set Space3) (f : Space3 → ℂ) (k : Space3) : ℂ :=
  open Classical in
  if k - p ∈ A then U (k - p) 0 0 * f k + U (k - p) 0 1 * f (p' + (k - p))
  else if k - p' ∈ A then U (k - p') 1 0 * f (p + (k - p')) + U (k - p') 1 1 * f k else f k

section One

variable {U : Space3 → Matrix (Fin 2) (Fin 2) ℂ} {p p' : Space3} {A : Set Space3}

lemma afterPulses_first (f : Space3 → ℂ) {κ : Space3} (hκ : κ ∈ A) :
    afterPulses U p p' A f (p + κ) = U κ 0 0 * f (p + κ) + U κ 0 1 * f (p' + κ) := by
  have h : p + κ - p = κ := add_sub_cancel_left _ _
  rw [afterPulses, ite_eq_left (by rwa [h]), h]

/-- The two selected regions of momenta don't overlap. -/
def Apart (p p' : Space3) (A : Set Space3) : Prop := ∀ κ ∈ A, p' + κ - p ∉ A

lemma afterPulses_second (hA : Apart p p' A) (f : Space3 → ℂ) {κ : Space3} (hκ : κ ∈ A) :
    afterPulses U p p' A f (p' + κ) = U κ 1 0 * f (p + κ) + U κ 1 1 * f (p' + κ) := by
  have h : p' + κ - p' = κ := add_sub_cancel_left _ _
  rw [afterPulses, ite_eq_right (hA κ hκ), ite_eq_left (by rwa [h]), h]

/-- A pulse keeps the number of atoms of the two momenta together. -/
lemma enorm_sq_unitary {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (a b : ℂ) :
    ‖V 0 0 * a + V 0 1 * b‖ₑ ^ 2 + ‖V 1 0 * a + V 1 1 * b‖ₑ ^ 2 = ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 := by
  have h : ‖V 0 0 * a + V 0 1 * b‖ ^ 2 + ‖V 1 0 * a + V 1 1 * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    obtain ⟨a1, a2, -, a4⟩ := column_facts hV
    have h := congrArg Complex.re (congrArg (fun z => starRingEnd ℂ a * b * z) a4)
    simp only [← Complex.normSq_eq_norm_sq, normSq_two, Complex.normSq_mul, mul_zero, Complex.zero_re] at h ⊢
    have e : (starRingEnd ℂ a * b * (starRingEnd ℂ (V 0 0) * V 0 1 + starRingEnd ℂ (V 1 0) * V 1 1)).re =
        (starRingEnd ℂ (V 0 0 * a) * (V 0 1 * b)).re + (starRingEnd ℂ (V 1 0 * a) * (V 1 1 * b)).re := by
      rw [← Complex.add_re]; congr 1; simp only [map_mul]; ring
    rw [e] at h
    linear_combination 2 * h + Complex.normSq a * a1 + Complex.normSq b * a2
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [e]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h]

lemma measurable_afterPulses {Λ : Type*} [MeasurableSpace Λ] (mU : ∀ i j, Measurable fun κ => U κ i j) (mA : MeasurableSet A) {f : Λ → Space3 → ℂ}
    (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry fun a => afterPulses U p p' A (f a)) := by
  have m1 : Measurable fun y : Λ × Space3 => f y.1 (p' + (y.2 - p)) := hf.comp (by fun_prop : Measurable fun y : Λ × Space3 => (y.1, p' + (y.2 - p)))
  have m2 : Measurable fun y : Λ × Space3 => f y.1 (p + (y.2 - p')) := hf.comp (by fun_prop : Measurable fun y : Λ × Space3 => (y.1, p + (y.2 - p')))
  have m3 : Measurable fun y : Λ × Space3 => f y.1 y.2 := hf
  have u : ∀ (r : Space3) i j, Measurable fun y : Λ × Space3 => U (y.2 - r) i j := fun r i j => (mU i j).comp (by fun_prop)
  refine Measurable.ite (mA.preimage (by fun_prop : Measurable fun y : Λ × Space3 => y.2 - p)) (((u p 0 0).mul m3).add ((u p 0 1).mul m1)) ?_
  exact Measurable.ite (mA.preimage (by fun_prop : Measurable fun y : Λ × Space3 => y.2 - p')) (((u p' 1 0).mul m2).add ((u p' 1 1).mul m3)) m3

/-- **The pulses keep the number of atoms**, all momenta together. -/
theorem lintegral_afterPulses (hU : ∀ κ, U κ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (mU : ∀ i j, Measurable fun κ => U κ i j)
    (mA : MeasurableSet A) (hA : Apart p p' A) {f : Space3 → ℂ} (hf : Measurable f) :
    ∫⁻ k, ‖afterPulses U p p' A f k‖ₑ ^ 2 = ∫⁻ k, ‖f k‖ₑ ^ 2 := by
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
  · have m0 : Measurable fun κ => ‖U κ 0 0 * f (p + κ) + U κ 0 1 * f (p' + κ)‖ₑ ^ 2 :=
      (((mU 0 0).mul (hf.comp (by fun_prop))).add ((mU 0 1).mul (hf.comp (by fun_prop)))).eNorm.pow_const 2
    have e1 : ∫⁻ κ in A, ‖afterPulses U p p' A f (p + κ)‖ₑ ^ 2 = ∫⁻ κ in A, ‖U κ 0 0 * f (p + κ) + U κ 0 1 * f (p' + κ)‖ₑ ^ 2 :=
      setLIntegral_congr_fun mA fun κ hκ => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) (afterPulses_first f hκ)
    have e2 : ∫⁻ κ in A, ‖afterPulses U p p' A f (p' + κ)‖ₑ ^ 2 = ∫⁻ κ in A, ‖U κ 1 0 * f (p + κ) + U κ 1 1 * f (p' + κ)‖ₑ ^ 2 :=
      setLIntegral_congr_fun mA fun κ hκ => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) (afterPulses_second hA f hκ)
    rw [← lintegral_add_left (mf p), e1, e2, ← lintegral_add_left m0]
    exact lintegral_congr fun κ => enorm_sq_unitary (hU κ) _ _
  · refine setLIntegral_congr_fun ((mS p).union (mS p')).compl fun k hk => ?_
    rw [Set.mem_compl_iff, Set.mem_union, not_or, hS] at hk
    simp only [afterPulses, ite_eq_right (show k - p ∉ A from hk.1), ite_eq_right (show k - p' ∉ A from hk.2)]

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

/-- The wave of a pair after the pulses `U` of the first and `V` of the second atom, in the momenta of both. The first atom is
near `p` or `p'`, the second near `-p` or `-p'`. -/
noncomputable def pairAfter (U V : Space3 → Matrix (Fin 2) (Fin 2) ℂ) (p p' : Space3) (A B : Set Space3) (Φ : Space3 → Space3 → ℂ)
    (k₁ k₂ : Space3) : ℂ := afterPulses U p p' A (fun a => afterPulses V (-p) (-p') B (Φ a) k₂) k₁

/-- **Where the two atoms of a pair are found**, if its wave in the two momenta is `Φ`. -/
noncomputable def momentumLaw (Φ : Space3 → Space3 → ℂ) : Measure (Space3 × Space3) :=
  (∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ • (volume : Measure (Space3 × Space3)).withDensity fun y => ‖Φ y.1 y.2‖ₑ ^ 2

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
lemma law_set (p p' : Space3) {D : Set (Space3 × Space3)} (mD : MeasurableSet D) (Φ : Space3 → Space3 → ℂ) (i j : Fin 2) :
    momentumLaw Φ (outcomeSet p p' D i j) = (∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ *
      ∫⁻ κ in D, ‖Φ (site p p' i + κ.1) (-site p p' j + κ.2)‖ₑ ^ 2 := by
  rw [momentumLaw, smul_apply, withDensity_apply _ (measurableSet_outcome p p' mD i j), setLIntegral_outcome, smul_eq_mul]

section Law

variable {U V : Space3 → Matrix (Fin 2) (Fin 2) ℂ} {p p' : Space3} {A B : Set Space3} {Φ : Space3 → Space3 → ℂ}
  (hU : ∀ κ, U κ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : ∀ κ, V κ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (mU : ∀ i j, Measurable fun κ => U κ i j) (mV : ∀ i j, Measurable fun κ => V κ i j) (mA : MeasurableSet A) (mB : MeasurableSet B)
  (hA : Apart p p' A) (hB : Apart (-p) (-p') B) (mΦ : Measurable (Function.uncurry Φ))

include mV mB mΦ in
lemma measurable_second : Measurable (Function.uncurry fun k₂ a => afterPulses V (-p) (-p') B (Φ a) k₂) :=
  (measurable_afterPulses mV mB mΦ).comp measurable_swap

include mU mA mV mB mΦ in
lemma measurable_pairAfter : Measurable (Function.uncurry (pairAfter U V p p' A B Φ)) :=
  (measurable_afterPulses mU mA (measurable_second mV mB mΦ)).comp measurable_swap

include hU mU mA hA mV mB mΦ in
/-- The second atom alone: the pulses of the first one don't show. -/
lemma lintegral_first (k₂ : Space3) : ∫⁻ k₁, ‖pairAfter U V p p' A B Φ k₁ k₂‖ₑ ^ 2 = ∫⁻ k₁, ‖afterPulses V (-p) (-p') B (Φ k₁) k₂‖ₑ ^ 2 :=
  lintegral_afterPulses hU mU mA hA ((measurable_second mV mB mΦ).comp (by fun_prop : Measurable fun a : Space3 => (k₂, a)))

include hU hV mU mV mA mB hA hB mΦ in
/-- The pulses keep the number of pairs. -/
lemma lintegral_pairAfter : ∫⁻ y : Space3 × Space3, ‖pairAfter U V p p' A B Φ y.1 y.2‖ₑ ^ 2 = ∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2 := by
  have m1 : Measurable fun y : Space3 × Space3 => ‖pairAfter U V p p' A B Φ y.1 y.2‖ₑ ^ 2 := (measurable_pairAfter mU mV mA mB mΦ).eNorm.pow_const 2
  have m2 : Measurable fun y : Space3 × Space3 => ‖afterPulses V (-p) (-p') B (Φ y.1) y.2‖ₑ ^ 2 := (measurable_afterPulses mV mB mΦ).eNorm.pow_const 2
  have m3 : Measurable fun y : Space3 × Space3 => ‖Φ y.1 y.2‖ₑ ^ 2 := mΦ.eNorm.pow_const 2
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ m1.aemeasurable, lintegral_congr fun k₂ => lintegral_first hU mU mV mA mB hA mΦ k₂,
    ← lintegral_prod_symm _ m2.aemeasurable, lintegral_prod _ m2.aemeasurable, lintegral_prod _ m3.aemeasurable]
  exact lintegral_congr fun k₁ => lintegral_afterPulses hV mV mB hB (mΦ.comp (by fun_prop : Measurable fun b : Space3 => (k₁, b)))

lemma isProbabilityMeasure_law (h0 : ∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2 ≠ 0) (h1 : ∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2 ≠ ⊤) :
    IsProbabilityMeasure (momentumLaw Φ) := ⟨by
  rw [momentumLaw, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩

/-- The wave near one of the four combinations of momenta, in terms of the four amplitudes before the pulses. -/
lemma enorm_pairAfter (hA : Apart p p' A) (hB : Apart (-p) (-p') B) {κ₁ κ₂ : Space3} (h₁ : κ₁ ∈ A) (h₂ : κ₂ ∈ B) (i j : Fin 2) :
    ‖pairAfter U V p p' A B Φ (site p p' i + κ₁) (-site p p' j + κ₂)‖ₑ ^ 2 = ENNReal.ofReal (outProb (U κ₁) (V κ₂)
      (fourPair (Φ (p + κ₁) (-p + κ₂)) (Φ (p + κ₁) (-p' + κ₂)) (Φ (p' + κ₁) (-p + κ₂)) (Φ (p' + κ₁) (-p' + κ₂))) i j) := by
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (Complex.normSq z) := fun z => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.normSq_eq_norm_sq]
  rw [e, outProb_fourPair]
  congr 2
  fin_cases i <;> fin_cases j <;>
    simp only [pairAfter, site, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      afterPulses_first _ h₁, afterPulses_second hA _ h₁, afterPulses_first _ h₂, afterPulses_second hB _ h₂] <;> ring

end Law
/-! ## D. The accidental coincidences don't know the laser phases -/

/-- The first atom alone: how often it is found at each momentum. -/
noncomputable def aloneFirst (Φ : Space3 → Space3 → ℂ) (k₁ : Space3) : ℝ≥0∞ := ∫⁻ k₂, ‖Φ k₁ k₂‖ₑ ^ 2

/-- The second atom alone. -/
noncomputable def aloneSecond (Φ : Space3 → Space3 → ℂ) (k₂ : Space3) : ℝ≥0∞ := ∫⁻ k₁, ‖Φ k₁ k₂‖ₑ ^ 2

/-- The chance that the two atoms of one pair are found in one of the four combinations. -/
noncomputable def trueShare (Φ : Space3 → Space3 → ℂ) (p p' : Space3) (D : Set (Space3 × Space3)) : ℝ≥0∞ :=
  ∑ i, ∑ j, momentumLaw Φ (outcomeSet p p' D i j)

/-- The same chance for two atoms of different pairs. -/
noncomputable def accidentalShare (Φ : Space3 → Space3 → ℂ) (p p' : Space3) (D : Set (Space3 × Space3)) : ℝ≥0∞ :=
  ∑ i, ∑ j, ((momentumLaw Φ).fst.prod (momentumLaw Φ).snd) (outcomeSet p p' D i j)

section Alone

variable {Φ : Space3 → Space3 → ℂ} (mΦ : Measurable (Function.uncurry Φ))
include mΦ

lemma measurable_alone : Measurable (aloneFirst Φ) ∧ Measurable (aloneSecond Φ) :=
  have m : Measurable (Function.uncurry fun k₁ k₂ => ‖Φ k₁ k₂‖ₑ ^ 2) := mΦ.eNorm.pow_const 2
  ⟨m.lintegral_prod_right, m.lintegral_prod_left⟩

lemma fst_law : (momentumLaw Φ).fst = (∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ • volume.withDensity (aloneFirst Φ) := by
  have m : Measurable fun y : Space3 × Space3 => ‖Φ y.1 y.2‖ₑ ^ 2 := mΦ.eNorm.pow_const 2
  ext s hs
  rw [Measure.fst_apply hs, momentumLaw, smul_apply, smul_apply, withDensity_apply _ hs, withDensity_apply _ (measurable_fst hs)]
  congr 1
  rw [← Set.prod_univ, Measure.volume_eq_prod, setLIntegral_prod _ m.aemeasurable]
  simp only [Measure.restrict_univ, aloneFirst]

lemma snd_law : (momentumLaw Φ).snd = (∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ • volume.withDensity (aloneSecond Φ) := by
  have m : Measurable fun y : Space3 × Space3 => ‖Φ y.1 y.2‖ₑ ^ 2 := mΦ.eNorm.pow_const 2
  ext s hs
  rw [Measure.snd_apply hs, momentumLaw, smul_apply, smul_apply, withDensity_apply _ hs, withDensity_apply _ (measurable_snd hs)]
  congr 1
  rw [← Set.univ_prod, Measure.volume_eq_prod, setLIntegral_prod_symm _ m.aemeasurable]
  simp only [Measure.restrict_univ, aloneSecond]

lemma accidentalShare_eq (p p' : Space3) {D : Set (Space3 × Space3)} (mD : MeasurableSet D) :
    accidentalShare Φ p p' D = (∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ * ((∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ *
      ∫⁻ κ in D, (∑ i, aloneFirst Φ (site p p' i + κ.1)) * ∑ j, aloneSecond Φ (-site p p' j + κ.2)) := by
  obtain ⟨m1, m2⟩ := measurable_alone mΦ
  have m3 : ∀ i, Measurable fun κ : Space3 × Space3 => aloneFirst Φ (site p p' i + κ.1) := fun i => m1.comp (by fun_prop)
  have m4 : ∀ j, Measurable fun κ : Space3 × Space3 => aloneSecond Φ (-site p p' j + κ.2) := fun j => m2.comp (by fun_prop)
  have one : ∀ i j, ((momentumLaw Φ).fst.prod (momentumLaw Φ).snd) (outcomeSet p p' D i j) = (∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ *
      ((∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ * ∫⁻ κ in D, aloneFirst Φ (site p p' i + κ.1) * aloneSecond Φ (-site p p' j + κ.2)) := fun i j => by
    rw [fst_law mΦ, snd_law mΦ, Measure.prod_smul_left, Measure.prod_smul_right, prod_withDensity m1 m2, smul_apply, smul_apply,
      withDensity_apply _ (measurableSet_outcome p p' mD i j), ← Measure.volume_eq_prod, setLIntegral_outcome]
    rfl
  simp only [accidentalShare, one, ← Finset.mul_sum]
  congr 2
  simp only [Finset.sum_mul_sum]
  have m5 : ∀ i j, Measurable fun κ : Space3 × Space3 => aloneFirst Φ (site p p' i + κ.1) * aloneSecond Φ (-site p p' j + κ.2) :=
    fun i j => (m3 i).mul (m4 j)
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => m5 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => m5 i j]

end Alone

/-- A pulse keeps the number of atoms of two waves together. -/
lemma lintegral_mix {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) {f g : Space3 → ℂ} (hf : Measurable f)
    (hg : Measurable g) : (∫⁻ k, ‖V 0 0 * f k + V 0 1 * g k‖ₑ ^ 2) + ∫⁻ k, ‖V 1 0 * f k + V 1 1 * g k‖ₑ ^ 2 =
      (∫⁻ k, ‖f k‖ₑ ^ 2) + ∫⁻ k, ‖g k‖ₑ ^ 2 := by
  have m : Measurable fun k => ‖V 0 0 * f k + V 0 1 * g k‖ₑ ^ 2 := ((hf.const_mul _).add (hg.const_mul _)).eNorm.pow_const 2
  rw [← lintegral_add_left m, ← lintegral_add_left (hf.eNorm.pow_const 2)]
  exact lintegral_congr fun k => enorm_sq_unitary hV _ _

section Free

variable {U V : Space3 → Matrix (Fin 2) (Fin 2) ℂ} {p p' : Space3} {A B : Set Space3} {Φ : Space3 → Space3 → ℂ}
  (hU : ∀ κ, U κ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : ∀ κ, V κ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (mU : ∀ i j, Measurable fun κ => U κ i j) (mV : ∀ i j, Measurable fun κ => V κ i j) (mA : MeasurableSet A) (mB : MeasurableSet B)
  (hA : Apart p p' A) (hB : Apart (-p) (-p') B) (mΦ : Measurable (Function.uncurry Φ))
include hU hV mU mV mA mB hA hB mΦ

omit hB mU mA in
lemma sum_aloneFirst (hB : Apart (-p) (-p') B) {κ : Space3} (hκ : κ ∈ A) :
    ∑ i, aloneFirst (pairAfter U V p p' A B Φ) (site p p' i + κ) = ∑ i, aloneFirst Φ (site p p' i + κ) := by
  have m : ∀ a : Space3, Measurable (afterPulses V (-p) (-p') B (Φ a)) := fun a =>
    (measurable_afterPulses mV mB mΦ).comp (by fun_prop : Measurable fun b : Space3 => (a, b))
  have k : ∀ a : Space3, ∫⁻ k₂, ‖afterPulses V (-p) (-p') B (Φ a) k₂‖ₑ ^ 2 = aloneFirst Φ a := fun a =>
    lintegral_afterPulses hV mV mB hB (mΦ.comp (by fun_prop : Measurable fun b : Space3 => (a, b)))
  simp only [Fin.sum_univ_two, site, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← k, ← k]
  simp only [aloneFirst, pairAfter, afterPulses_first _ hκ, afterPulses_second hA _ hκ]
  exact lintegral_mix (hU κ) (m _) (m _)

lemma sum_aloneSecond {κ : Space3} (hκ : κ ∈ B) :
    ∑ j, aloneSecond (pairAfter U V p p' A B Φ) (-site p p' j + κ) = ∑ j, aloneSecond Φ (-site p p' j + κ) := by
  have m : ∀ b : Space3, Measurable fun a => Φ a b := fun b => mΦ.comp (by fun_prop : Measurable fun a : Space3 => (a, b))
  simp only [aloneSecond, lintegral_first hU mU mV mA mB hA mΦ, Fin.sum_univ_two, site, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, afterPulses_first _ hκ, afterPulses_second hB _ hκ]
  exact lintegral_mix (hV κ) (m _) (m _)

/-- **The accidental coincidences don't depend on the pulses.** -/
theorem accidentalShare_pairAfter {D : Set (Space3 × Space3)} (mD : MeasurableSet D)
    (hD : D ⊆ A ×ˢ B) : accidentalShare (pairAfter U V p p' A B Φ) p p' D = accidentalShare Φ p p' D := by
  have eN := lintegral_pairAfter hU hV mU mV mA mB hA hB mΦ
  rw [accidentalShare_eq (measurable_pairAfter mU mV mA mB mΦ) p p' mD, accidentalShare_eq mΦ p p' mD, eN]
  congr 2
  refine setLIntegral_congr_fun mD fun κ hκ => ?_
  rw [sum_aloneFirst hU hV mV mB hA mΦ hB (hD hκ).1, sum_aloneSecond hU hV mU mV mA mB hA hB mΦ (hD hκ).2]

/-- The probability of one outcome. -/
lemma law_outcome {D : Set (Space3 × Space3)} (mD : MeasurableSet D) (hD : D ⊆ A ×ˢ B) (i j : Fin 2) :
    momentumLaw (pairAfter U V p p' A B Φ) (outcomeSet p p' D i j) = (∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ *
      ∫⁻ κ in D, ENNReal.ofReal (outProb (U κ.1) (V κ.2) (fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2)) (Φ (p' + κ.1) (-p + κ.2))
        (Φ (p' + κ.1) (-p' + κ.2))) i j) := by
  rw [momentumLaw, lintegral_pairAfter hU hV mU mV mA mB hA hB mΦ, smul_apply, withDensity_apply _ (measurableSet_outcome p p' mD i j),
    setLIntegral_outcome, smul_eq_mul]
  congr 1
  exact setLIntegral_congr_fun mD fun κ hκ => enorm_pairAfter hA hB (hD hκ).1 (hD hκ).2 i j

/-- The four outcomes together: their number doesn't depend on the pulses either. -/
lemma trueShare_eq {D : Set (Space3 × Space3)} (mD : MeasurableSet D) (hD : D ⊆ A ×ˢ B) :
    trueShare (pairAfter U V p p' A B Φ) p p' D = (∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ *
      ∫⁻ κ in D, ENNReal.ofReal ((‖Φ (p + κ.1) (-p + κ.2)‖ ^ 2 + ‖Φ (p' + κ.1) (-p' + κ.2)‖ ^ 2) +
        (‖Φ (p + κ.1) (-p' + κ.2)‖ ^ 2 + ‖Φ (p' + κ.1) (-p + κ.2)‖ ^ 2)) := by
  have mP := measurable_pairAfter (p := p) (p' := p') mU mV mA mB mΦ
  have mo : ∀ i j, Measurable fun κ : Space3 × Space3 => ‖pairAfter U V p p' A B Φ (site p p' i + κ.1) (-site p p' j + κ.2)‖ₑ ^ 2 := fun i j =>
    (mP.comp (by fun_prop : Measurable fun κ : Space3 × Space3 => (site p p' i + κ.1, -site p p' j + κ.2))).eNorm.pow_const 2
  have e : ∀ i j, momentumLaw (pairAfter U V p p' A B Φ) (outcomeSet p p' D i j) = (∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2)⁻¹ *
      ∫⁻ κ in D, ‖pairAfter U V p p' A B Φ (site p p' i + κ.1) (-site p p' j + κ.2)‖ₑ ^ 2 := fun i j => by
    rw [momentumLaw, lintegral_pairAfter hU hV mU mV mA mB hA hB mΦ, smul_apply, withDensity_apply _ (measurableSet_outcome p p' mD i j),
      setLIntegral_outcome, smul_eq_mul]
  simp only [trueShare, e, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => mo i j).symm, ← lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => mo i j]
  refine setLIntegral_congr_fun mD fun κ hκ => ?_
  have pos : ∀ (S : PairState) i j, 0 ≤ outProb (U κ.1) (V κ.2) S i j := fun S i j => Complex.normSq_nonneg _
  rw [← sum_outProb_four (hU κ.1) (hV κ.2)]
  simp only [enorm_pairAfter hA hB (hD hκ).1 (hD hκ).2, Fin.sum_univ_two]
  rw [← ENNReal.ofReal_add (pos _ _ _) (pos _ _ _), ← ENNReal.ofReal_add (pos _ _ _) (pos _ _ _),
    ← ENNReal.ofReal_add (add_nonneg (pos _ _ _) (pos _ _ _)) (add_nonneg (pos _ _ _) (pos _ _ _))]
  congr 1; ring

end Free

/-- Without pulses nothing changes. -/
lemma pairAfter_one (p p' : Space3) (A B : Set Space3) (Φ : Space3 → Space3 → ℂ) :
    pairAfter (fun _ => 1) (fun _ => 1) p p' A B Φ = Φ := by
  have one : ∀ (p p' : Space3) (A : Set Space3) (f : Space3 → ℂ) k, afterPulses (fun _ => 1) p p' A f k = f k := fun p p' A f k => by
    simp [afterPulses]
  funext k₁ k₂
  simp only [pairAfter, one]


end PhyslibColdAtoms.Scattering
