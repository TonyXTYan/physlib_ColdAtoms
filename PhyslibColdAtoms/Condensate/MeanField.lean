/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.MixedStates

/-!
# The mean-field limit: no correlated state does better

## Overview

`N` bosons with the pair interaction `w/(N - 1)`, weak enough that each atom feels a potential of
fixed size. `ManyAtoms.groundEnergy_div_le` says that their lowest energy per atom is at most the
lowest Hartree energy `e`, that of all atoms in one state. Here it is shown that no state of the `N`
atoms, however correlated, does better in the limit `N → ∞`.

The proof covers every interaction `w = w₁ - w₂` with `w₁` and `w₂` measurable and of positive type:
repulsive, attractive or of both signs. Every `w` with an integrable Fourier transform is of this
form. Such a `w` is bounded, so a `1/r` or hard-core interaction is not covered.

## Idea

*Repulsive part.* For `w₁` of positive type, `∑ᵢⱼ w₁(xᵢ - xⱼ)` is at least what a cloud with the density
`Q` of the atoms gives, up to the self-energies `N w₁(0)`, which are small next to `N²`.

*Attractive part.* Here correlations do lower the energy, but bosons cannot have pair correlations
without sharing states. Divide the atoms into `n` atoms at `X` and `k` atoms at `Y`. By symmetry the
attraction may be counted between the groups only, and even twice, if the same amount is put back as a
repulsion among the `Y`. For fixed `Y` the atoms at `X` now see fixed charges, and `w₂` completes a
square again.

*One state.* What is left is the Hartree energy of a mixture: the states of one atom, for each position
of the others. `mixture_ge_integral` says that this is not below `e`.

## Key results

* `energy_ge_positive` : for `w` of positive type, `E/N ≥ e - w(0)/(2(N - 1))` for every state.
* `energy_ge` : for `w = w₁ - w₂` and `N = n + 1 + k`, `E/N ≥ e - w₁(0)/(2n) - w₂(0)/k`.
* `meanFieldLimit` : `ManyAtoms.MeanFieldLimit` holds for these interactions and any `V ≥ 0`.
* `meanFieldLimit_cosTransform` : so it holds for every `w` with an integrable Fourier transform.

Nothing is assumed about a state of lowest energy: that one exists is not needed.

## References

The result and both bounds are known: M. Lewin, *Mean-field limit of Bose systems: rigorous results*,
arXiv:1510.04407, Section 3, where the argument for the attractive part is traced to J.-M. Lévy-Leblond,
*Nonsaturation of gravitational forces*, J. Math. Phys. 10 (1969) 806. Here random samples take the place
of Fourier transforms and of the Hoffmann-Ostenhof inequality for a general density.
-/

namespace PhyslibColdAtoms.ManyAtoms

open MeasureTheory Filter Topology Finset Constants

variable {d n k : ℕ}

/-! ## A. Configurations -/

/-- A function that is continuous in the position of each atom is measurable. -/
theorem measurable_of_continuous_each : ∀ {n : ℕ} {Φ : (Fin n → Pos d) → ℂ},
    (∀ i X, Continuous fun y => Φ (Function.update X i y)) → Measurable Φ
  | 0, Φ, _ => by
    have h : Φ = fun _ => Φ 0 := funext fun X => congrArg Φ (Subsingleton.elim _ _)
    rw [h]
    exact measurable_const
  | n + 1, Φ, h => by
    have h1 : Measurable (Function.uncurry fun (x : Pos d) (Y : Fin n → Pos d) =>
        Φ (Fin.cons x Y)) := by
      refine measurable_uncurry_of_continuous_of_measurable (fun Y => ?_) fun x => ?_
      · have h2 := h 0 (Fin.cons 0 Y)
        simpa only [Fin.update_cons_zero] using h2
      · refine measurable_of_continuous_each fun i Y => ?_
        have h2 := h i.succ (Fin.cons x Y)
        simpa only [← Fin.cons_update] using h2
    have h2 : Φ = (Function.uncurry fun (x : Pos d) (Y : Fin n → Pos d) => Φ (Fin.cons x Y)) ∘
        fun X => (X 0, Fin.tail X) := by
      ext X
      simp only [Function.comp, Function.uncurry, Fin.cons_self_tail]
    rw [h2]
    exact h1.comp ((measurable_pi_apply 0).prodMk
      (measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.succ i)))

/-- The first atom at `x`, the others at `Y`. -/
def consE (d n : ℕ) : Pos d × (Fin n → Pos d) ≃ᵐ (Fin (n + 1) → Pos d) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Pos d) 0).symm

theorem consE_apply (p : Pos d × (Fin n → Pos d)) : consE d n p = Fin.cons p.1 p.2 :=
  Fin.insertNth_zero' p.1 p.2

theorem measurePreserving_consE : MeasurePreserving (consE d n) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Pos d) 0).symm

/-- `n` atoms at `X` and `k` more at `Y`. -/
def appendE (d n k : ℕ) : (Fin n → Pos d) × (Fin k → Pos d) ≃ᵐ (Fin (n + k) → Pos d) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin k => Pos d).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Pos d) finSumFinEquiv)

theorem appendE_apply (p : (Fin n → Pos d) × (Fin k → Pos d)) :
    appendE d n k p = Fin.append p.1 p.2 := by
  ext i a
  refine congrFun ?_ a
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  refine (Equiv.piCongrLeft_apply_apply (fun _ => Pos d) finSumFinEquiv _ j).trans ?_
  rcases j with j | j
  · simp only [finSumFinEquiv_apply_left, Fin.append_left]; rfl
  · simp only [finSumFinEquiv_apply_right, Fin.append_right]; rfl

theorem measurePreserving_appendE : MeasurePreserving (appendE d n k) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => Pos d)).symm.trans
    (volume_measurePreserving_piCongrLeft (fun _ => Pos d) finSumFinEquiv)

theorem measurePreserving_perm (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun X : Fin n → Pos d => X ∘ σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => Pos d) σ.symm
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => Pos d) σ.symm) =
      fun X : Fin n → Pos d => X ∘ σ := by
    ext X i a
    refine congrFun ?_ a
    have h2 := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Pos d) σ.symm X (σ i)
    rw [Equiv.symm_apply_apply] at h2
    exact h2
  rwa [e] at h

/-- Relabelling the atoms does not change an integral. -/
theorem integral_perm (σ : Equiv.Perm (Fin n)) (F : (Fin n → Pos d) → ℝ) :
    ∫ X, F (X ∘ σ) = ∫ X, F X := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => Pos d) σ.symm
  have h1 := h.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Pos d) σ.symm) F
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun X => congrArg F ?_)
  ext i a
  refine congrFun ?_ a
  have h2 := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Pos d) σ.symm X (σ i)
  rw [Equiv.symm_apply_apply] at h2
  exact h2.symm

/-- Two different atoms can be relabelled as any two others. -/
theorem exists_perm {i j i' j' : Fin n} (h : i ≠ j) (h' : i' ≠ j') :
    ∃ σ : Equiv.Perm (Fin n), σ i' = i ∧ σ j' = j := by
  refine ⟨(Equiv.swap i' i).trans (Equiv.swap (Equiv.swap i' i j') j), ?_, by simp⟩
  have h1 : Equiv.swap i' i j' ≠ i := fun h2 =>
    h' ((Equiv.swap i' i).injective (h2.trans (Equiv.swap_apply_left i' i).symm)).symm
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne h1.symm h

/-! ## B. The distribution of the atoms -/

section Law

variable {α : Type*} [MeasureSpace α] {Φ : α → ℂ}

/-- The probability distribution with density `|Φ|²`. -/
noncomputable def law (Φ : α → ℂ) : Measure α :=
  volume.withDensity fun X => ENNReal.ofReal (‖Φ X‖ ^ 2)

theorem integral_law (hm : Measurable Φ) (G : α → ℝ) : ∫ X, G X ∂(law Φ) = ∫ X, G X * ‖Φ X‖ ^ 2 := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (hm.norm.pow_const 2).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg ‖Φ X‖), smul_eq_mul, mul_comm]

theorem integrable_law_iff (hm : Measurable Φ) {G : α → ℝ} :
    Integrable G (law Φ) ↔ Integrable fun X => G X * ‖Φ X‖ ^ 2 := by
  rw [law, integrable_withDensity_iff_integrable_smul' (hm.norm.pow_const 2).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

theorem isProbabilityMeasure_law (h1 : ∫ X, ‖Φ X‖ ^ 2 = 1) : IsProbabilityMeasure (law Φ) := by
  have hi : Integrable fun X => ‖Φ X‖ ^ 2 := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _), h1,
    ENNReal.ofReal_one]

/-- What holds almost everywhere holds for almost all atoms, and there `Φ ≠ 0`. -/
theorem ae_law (hm : Measurable Φ) {p : α → Prop} (h : ∀ᵐ X, p X) : ∀ᵐ X ∂(law Φ), p X ∧ Φ X ≠ 0 := by
  rw [law, ae_withDensity_iff (hm.norm.pow_const 2).ennreal_ofReal]
  filter_upwards [h] with X hX h0
  refine ⟨hX, fun h2 => h0 ?_⟩
  rw [h2]; simp

theorem integrable_mul_density (hi : Integrable fun X => ‖Φ X‖ ^ 2) {G : α → ℝ} (hG : Measurable G)
    {C : ℝ} (hC : ∀ X, |G X| ≤ C) : Integrable fun X => G X * ‖Φ X‖ ^ 2 :=
  hi.bdd_mul hG.aestronglyMeasurable (Eventually.of_forall hC)

/-- Averages over one atom. -/
theorem integral_marginal {Φ : (Fin n → Pos d) → ℂ} (hm : Measurable Φ) (i : Fin n) {U : Pos d → ℝ}
    (hU : Measurable U) :
    ∫ x, U x ∂((law Φ).map fun X => X i) = ∫ X, U (X i) * ‖Φ X‖ ^ 2 := by
  rw [integral_map (measurable_pi_apply i).aemeasurable hU.aestronglyMeasurable, integral_law hm]

/-- If the states `ψ_Y` have on average the density `Q`, then two independent ones have on average the
interaction energy of `Q` with itself. -/
theorem integral_pairing_average {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure (Pos d)} [IsProbabilityMeasure Q] {ψ : Ω → Pos d → ℂ}
    (hψ : Measurable fun z : Ω × Pos d => ψ z.1 z.2)
    (hint : ∀ Y, Integrable (fun x => ‖ψ Y x‖ ^ 2) ∧ ∫ x, ‖ψ Y x‖ ^ 2 ≤ 1)
    (key : ∀ g : Pos d → ℝ, Measurable g → (∃ B, ∀ x, |g x| ≤ B) →
      ∫ Y, (∫ x, g x * ‖ψ Y x‖ ^ 2) ∂P = ∫ x, g x ∂Q)
    {w : Pos d → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    Measurable (fun z : Ω × Ω => pairing w (ψ z.1) (ψ z.2)) ∧
      ∫ z, pairing w (ψ z.1) (ψ z.2) ∂(P.prod P) = ∫ z, w (z.1 - z.2) ∂(Q.prod Q) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- interaction of a state with the point `x'`
  obtain ⟨G, hG⟩ : ∃ G : Ω → Pos d → ℝ, ∀ Y x', G Y x' = ∫ x, w (x - x') * ‖ψ Y x‖ ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  have hGm : Measurable fun z : Ω × Pos d => G z.1 z.2 := by
    have h2 : Measurable fun z : (Ω × Pos d) × Pos d => w (z.2 - z.1.2) * ‖ψ z.1.1 z.2‖ ^ 2 :=
      (hwm.comp (measurable_snd.sub measurable_fst.snd)).mul
        ((hψ.comp (measurable_fst.fst.prodMk measurable_snd)).norm.pow_const 2)
    simp only [hG]
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hGb : ∀ Y x', |G Y x'| ≤ C := fun Y x' => by
    have h2 : ‖∫ x, w (x - x') * ‖ψ Y x‖ ^ 2‖ ≤ ∫ x, C * ‖ψ Y x‖ ^ 2 := by
      refine norm_integral_le_of_norm_le ((hint Y).1.const_mul C) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖ψ Y x‖)]
      exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)
    rw [integral_const_mul, ← hG] at h2
    exact h2.trans (mul_le_of_le_one_right hC0 (hint Y).2)
  have hpair : ∀ Y Y', pairing w (ψ Y) (ψ Y') = ∫ x', G Y x' * ‖ψ Y' x'‖ ^ 2 := fun Y Y' => by
    rw [pairing, Measure.volume_eq_prod,
      integral_prod_symm _ (integrable_pairing hwm hC (hint Y).1 (hint Y').1)]
    simp only [hG, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x' =>
      integral_congr_ae (Eventually.of_forall fun x => by simp only; ring))
  have hD : Measurable fun z : Ω × Ω => pairing w (ψ z.1) (ψ z.2) := by
    simp only [hpair]
    have h2 : Measurable fun z : (Ω × Ω) × Pos d => G z.1.1 z.2 * ‖ψ z.1.2 z.2‖ ^ 2 :=
      (hGm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        ((hψ.comp (measurable_fst.snd.prodMk measurable_snd)).norm.pow_const 2)
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  refine ⟨hD, ?_⟩
  have hDb : ∀ z : Ω × Ω, |pairing w (ψ z.1) (ψ z.2)| ≤ C := fun z => by
    refine (abs_pairing_le hC (hint z.1).1 (hint z.2).1).trans (mul_le_of_le_one_right hC0 ?_)
    exact (mul_le_mul (hint z.1).2 (hint z.2).2 (integral_nonneg fun x => sq_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have i1 : Integrable (fun z : Pos d × Pos d => w (z.1 - z.2)) (Q.prod Q) :=
    integrable_of_bdd (hwm.comp measurable_sub) fun z => hC _
  have i2 : Integrable (fun z : Ω × Pos d => G z.1 z.2) (P.prod Q) :=
    integrable_of_bdd hGm fun z => hGb _ _
  have h2 : ∀ Y, ∫ Y', pairing w (ψ Y) (ψ Y') ∂P = ∫ x', G Y x' ∂Q := fun Y => by
    simp only [hpair]
    exact key (G Y) (hGm.comp measurable_prodMk_left) ⟨C, hGb Y⟩
  have h3 : ∀ x', ∫ Y, G Y x' ∂P = ∫ x, w (x - x') ∂Q := fun x' => by
    simp only [hG]
    exact key (fun x => w (x - x')) (hwm.comp (measurable_sub_const x')) ⟨C, fun x => hC _⟩
  rw [integral_prod _ (integrable_of_bdd hD hDb), integral_prod_symm _ i1]
  simp only [h2]
  rw [integral_integral_swap i2]
  simp only [h3]

end Law

/-! ## C. Gases -/

/-- Wave functions of `n` bosons with a finite energy, not normalised. -/
structure IsGas (V : Pos d → ℝ) (Φ : (Fin n → Pos d) → ℂ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin n)) X, Φ (X ∘ σ) = Φ X
  density : Integrable fun X => ‖Φ X‖ ^ 2
  diff : ∀ i X, Differentiable ℝ fun y => Φ (Function.update X i y)
  kinetic : ∀ i, Integrable (gradSqAt i Φ)
  potential : ∀ i, Integrable fun X => V (X i) * ‖Φ X‖ ^ 2

/-- Kinetic and potential energy of atom `i`. -/
noncomputable def oneBodyAt (m : ℝ) (V : Pos d → ℝ) (i : Fin n) (Φ : (Fin n → Pos d) → ℂ) : ℝ :=
  ℏ ^ 2 / (2 * m) * (∫ X, gradSqAt i Φ X) + ∫ X, V (X i) * ‖Φ X‖ ^ 2

theorem IsState.isGas {V w : Pos d → ℝ} {Ψ : (Fin n → Pos d) → ℂ} (h : IsState V w Ψ) : IsGas V Ψ where
  symm := h.symm
  density := by
    by_contra h2
    have h1 := h.norm
    rw [integral_undef h2] at h1
    exact zero_ne_one h1
  diff := h.diff
  kinetic := h.kinetic
  potential := h.potential

section Gas

variable {V : Pos d → ℝ} {Φ : (Fin n → Pos d) → ℂ} (h : IsGas V Φ)

include h

theorem IsGas.measurable : Measurable Φ :=
  measurable_of_continuous_each fun i X => (h.diff i X).continuous

theorem gradSqAt_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) (X : Fin n → Pos d) :
    gradSqAt i Φ (X ∘ σ) = gradSqAt (σ i) Φ X := by
  have e : (fun y => Φ (Function.update (X ∘ σ) i y)) = fun y => Φ (Function.update X (σ i) y) := by
    ext y
    rw [← h.symm σ (Function.update X (σ i) y), Function.update_comp_equiv, Equiv.symm_apply_apply]
  simp only [gradSqAt, e, Function.comp]

/-- All atoms have the same energy. -/
theorem oneBodyAt_eq (m : ℝ) (i j : Fin n) : oneBodyAt m V i Φ = oneBodyAt m V j Φ := by
  have h1 := integral_perm (Equiv.swap i j) (gradSqAt i Φ)
  have h2 := integral_perm (Equiv.swap i j) fun X => V (X i) * ‖Φ X‖ ^ 2
  simp only [gradSqAt_perm h, h.symm, Equiv.swap_apply_left, Function.comp] at h1 h2
  rw [oneBodyAt, oneBodyAt, h1, h2]

/-- All atoms have the same distribution. -/
theorem integral_atom (U : Pos d → ℝ) (i j : Fin n) :
    ∫ X, U (X i) * ‖Φ X‖ ^ 2 = ∫ X, U (X j) * ‖Φ X‖ ^ 2 := by
  have h2 := integral_perm (Equiv.swap i j) fun X => U (X i) * ‖Φ X‖ ^ 2
  simp only [h.symm, Equiv.swap_apply_left, Function.comp] at h2
  exact h2.symm

/-- All pairs of atoms have the same distribution. -/
theorem integral_two (F : Pos d → Pos d → ℝ) {i j i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j') :
    ∫ X, F (X i) (X j) * ‖Φ X‖ ^ 2 = ∫ X, F (X i') (X j') * ‖Φ X‖ ^ 2 := by
  obtain ⟨σ, hi, hj⟩ := exists_perm hij hij'
  have h2 := integral_perm σ fun X => F (X i') (X j') * ‖Φ X‖ ^ 2
  simp only [h.symm, Function.comp, hi, hj] at h2
  exact h2

theorem IsGas.const_mul (c : ℂ) : IsGas V fun X => c * Φ X where
  symm σ X := by rw [h.symm]
  density := by
    simp only [norm_mul, mul_pow]
    exact h.density.const_mul _
  diff i X := (h.diff i X).const_mul c
  kinetic i := by
    have e : gradSqAt i (fun X => c * Φ X) = fun X => ‖c‖ ^ 2 * gradSqAt i Φ X :=
      funext fun X => gradSq_const_mul (h.diff i X) c _
    rw [e]
    exact (h.kinetic i).const_mul _
  potential i := by
    simp only [norm_mul, mul_pow, mul_left_comm (V _)]
    exact (h.potential i).const_mul _

theorem oneBodyAt_const_mul (m : ℝ) (i : Fin n) (c : ℂ) :
    oneBodyAt m V i (fun X => c * Φ X) = ‖c‖ ^ 2 * oneBodyAt m V i Φ := by
  have e : ∀ X, gradSqAt i (fun X => c * Φ X) X = ‖c‖ ^ 2 * gradSqAt i Φ X :=
    fun X => gradSq_const_mul (h.diff i X) c _
  simp only [oneBodyAt, e, norm_mul, mul_pow, mul_left_comm (V _), integral_const_mul]
  ring

end Gas

/-! ## D. One atom, for fixed positions of the others -/

/-- The wave function of the first atom, with the others at `Y`. -/
def slice (Φ : (Fin (n + 1) → Pos d) → ℂ) (Y : Fin n → Pos d) (x : Pos d) : ℂ := Φ (Fin.cons x Y)

theorem gradSqAt_cons (Φ : (Fin (n + 1) → Pos d) → ℂ) (x : Pos d) (Y : Fin n → Pos d) :
    gradSqAt 0 Φ (Fin.cons x Y) = gradSq (slice Φ Y) x := by
  simp only [gradSqAt, Fin.update_cons_zero, Fin.cons_zero]
  rfl

/-- Fubini for the first atom. -/
theorem integral_cons {F : (Fin (n + 1) → Pos d) → ℝ} (hF : Integrable F) :
    Integrable (fun Y : Fin n → Pos d => ∫ x, F (Fin.cons x Y)) ∧
      ∫ Y : Fin n → Pos d, ∫ x, F (Fin.cons x Y) = ∫ X, F X := by
  have h1 := (measurePreserving_consE (d := d) (n := n)).integrable_comp_emb
    (consE d n).measurableEmbedding |>.2 hF
  have h2 := (measurePreserving_consE (d := d) (n := n)).integral_comp' F
  simp only [Function.comp_def, consE_apply] at h1 h2
  rw [Measure.volume_eq_prod] at h1 h2
  exact ⟨h1.integral_prod_right, by rw [← h2, integral_prod_symm _ h1]⟩

theorem ae_integrable_cons {F : (Fin (n + 1) → Pos d) → ℝ} (hF : Integrable F) :
    ∀ᵐ Y : Fin n → Pos d, Integrable fun x => F (Fin.cons x Y) := by
  have h1 := (measurePreserving_consE (d := d) (n := n)).integrable_comp_emb
    (consE d n).measurableEmbedding |>.2 hF
  simp only [Function.comp_def, consE_apply] at h1
  rw [Measure.volume_eq_prod] at h1
  exact h1.prod_left_ae

section Slice

variable {V : Pos d → ℝ} {Φ : (Fin (n + 1) → Pos d) → ℂ} (h : IsGas V Φ)

include h

theorem ae_isWave_slice : ∀ᵐ Y, IsWave V (slice Φ Y) := by
  filter_upwards [ae_integrable_cons h.density, ae_integrable_cons (h.kinetic 0),
    ae_integrable_cons (h.potential 0)] with Y h1 h2 h3
  refine ⟨?_, h1, ?_, ?_⟩
  · have h4 := h.diff 0 (Fin.cons 0 Y)
    simp only [Fin.update_cons_zero] at h4
    exact h4
  · simpa only [gradSqAt_cons] using h2
  · simp only [Fin.cons_zero] at h3
    exact h3

theorem integral_oneBody_slice (m : ℝ) : Integrable (fun Y => oneBody m V (slice Φ Y)) ∧
    ∫ Y, oneBody m V (slice Φ Y) = oneBodyAt m V 0 Φ := by
  obtain ⟨h1, h2⟩ := integral_cons (h.kinetic 0)
  obtain ⟨h3, h4⟩ := integral_cons (h.potential 0)
  simp only [gradSqAt_cons, Fin.cons_zero] at h1 h2 h3 h4
  refine ⟨(h1.const_mul _).add h3, ?_⟩
  simp only [oneBody]
  rw [oneBodyAt, ← h2, ← h4, ← integral_const_mul]
  exact integral_add (h1.const_mul _) h3

theorem measurable_slice :
    Measurable fun z : (Fin n → Pos d) × Pos d => slice Φ z.1 z.2 := by
  have h1 := h.measurable.comp ((consE d n).measurable.comp measurable_swap)
  simp only [Function.comp_def, consE_apply] at h1
  exact h1

/-- **The mixture of all states that the first atom has, for the possible positions of the others, is
not below the best state.** `Q` is the distribution of the first atom. -/
theorem mixture_ge_gas {w : Pos d → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) {m : ℝ}
    (hm : 0 < m) (hV : ∀ x, 0 ≤ V x) {e : ℝ} (he : IsHartreeBound m V w e) (h1 : ∫ X, ‖Φ X‖ ^ 2 = 1) :
    e ≤ oneBodyAt m V 0 Φ + 1 / 2 * ∫ z, w (z.1 - z.2)
      ∂(((law Φ).map fun X => X 0).prod ((law Φ).map fun X => X 0)) := by
  have hΦ := h.measurable
  have hL := isProbabilityMeasure_law h1
  set Q := (law Φ).map fun X => X 0
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).2 hL
  have hs := measurable_slice h
  -- the probability of the others being at `Y`
  set p : (Fin n → Pos d) → ℝ := fun Y => ∫ x, ‖slice Φ Y x‖ ^ 2 with hp
  have hp0 : ∀ Y, 0 ≤ p Y := fun Y => integral_nonneg fun x => sq_nonneg _
  have hpm : Measurable p :=
    ((hs.norm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  set q : (Fin n → Pos d) → ℂ := fun Y => ((√(p Y) : ℝ) : ℂ) with hq
  have hqm : Measurable q := by fun_prop
  have hq2 : ∀ Y, ‖q Y‖ ^ 2 = p Y := fun Y => by
    rw [hq, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp0 Y)]
  have hP : IsProbabilityMeasure (law q) := isProbabilityMeasure_law (by
    simp only [hq2]; exact (integral_cons h.density).2.trans h1)
  -- the state of the first atom
  set ψ : (Fin n → Pos d) → Pos d → ℂ := fun Y x => (q Y)⁻¹ * slice Φ Y x with hψ
  have hψm : Measurable fun z : (Fin n → Pos d) × Pos d => ψ z.1 z.2 :=
    (hqm.comp measurable_fst).inv.mul hs
  have hψ2 : ∀ Y x, ‖ψ Y x‖ ^ 2 = (p Y)⁻¹ * ‖slice Φ Y x‖ ^ 2 := fun Y x => by
    rw [hψ, norm_mul, mul_pow, norm_inv, inv_pow, hq2]
  have hint : ∀ Y, Integrable (fun x => ‖ψ Y x‖ ^ 2) ∧ ∫ x, ‖ψ Y x‖ ^ 2 ≤ 1 := fun Y => by
    simp only [hψ2, integral_const_mul]
    refine ⟨?_, ?_⟩
    · by_cases h0 : p Y = 0
      · simp [h0]
      · refine Integrable.const_mul ?_ _
        by_contra h2
        exact h0 (integral_undef h2)
    · exact inv_mul_le_one
  -- averages over the first atom
  have key : ∀ g : Pos d → ℝ, Measurable g → (∃ B, ∀ x, |g x| ≤ B) →
      ∫ Y, (∫ x, g x * ‖ψ Y x‖ ^ 2) ∂(law q) = ∫ x, g x ∂Q := fun g hg ⟨B, hB⟩ => by
    have i1 : Integrable fun X : Fin (n + 1) → Pos d => g (X 0) * ‖Φ X‖ ^ 2 :=
      integrable_mul_density h.density (hg.comp (measurable_pi_apply 0)) fun X => hB _
    rw [integral_law hqm, integral_marginal hΦ 0 hg, ← (integral_cons i1).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_isWave_slice h] with Y hY
    simp only [hq2, hψ2, mul_left_comm (g _), integral_const_mul, Fin.cons_zero]
    by_cases h0 : p Y = 0
    · have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hY.density).1 h0
      rw [h0, mul_zero]
      symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h2] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      change g x * ‖slice Φ Y x‖ ^ 2 = 0
      rw [hx, mul_zero]
    · rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      rfl
  obtain ⟨hD, hDD⟩ := integral_pairing_average (P := law q) (Q := Q) hψm hint key hwm hC
  -- the energy of the first atom
  obtain ⟨o1, o2⟩ := integral_oneBody_slice h m
  have hae := ae_law hqm (ae_isWave_slice h)
  have hone : ∀ Y, IsWave V (slice Φ Y) → oneBody m V (ψ Y) * ‖q Y‖ ^ 2 =
      if p Y = 0 then 0 else oneBody m V (slice Φ Y) := fun Y hY => by
    rw [hψ, oneBody_const_mul hY.diff, norm_inv, inv_pow, hq2]
    split_ifs with h0
    · rw [h0, mul_zero]
    · field_simp
  have hoi : Integrable (fun Y => oneBody m V (ψ Y) * ‖q Y‖ ^ 2) := by
    refine Integrable.congr (f := fun Y => ({Y | p Y = 0}ᶜ).indicator
      (fun Y => oneBody m V (slice Φ Y)) Y)
      (o1.indicator (hpm (measurableSet_singleton 0)).compl) ?_
    filter_upwards [ae_isWave_slice h] with Y hY
    rw [hone Y hY]
    by_cases h0 : p Y = 0 <;> simp [h0]
  have ho : ∫ Y, oneBody m V (ψ Y) ∂(law q) ≤ oneBodyAt m V 0 Φ := by
    rw [integral_law hqm, ← o2]
    refine integral_mono_ae hoi o1 ?_
    filter_upwards [ae_isWave_slice h] with Y hY
    rw [hone Y hY]
    split_ifs
    · exact oneBody_nonneg hm hV _
    · exact le_rfl
  have hmix := mixture_ge_integral hwm hC hm he (P := law q) (ψ := ψ) (by
      filter_upwards [hae] with Y hY
      refine ⟨hY.1.const_mul _, ?_⟩
      have h0 : p Y ≠ 0 := fun h2 => hY.2 (by rw [hq]; simp [h2])
      simp only [hψ2, integral_const_mul]
      exact inv_mul_cancel₀ h0) hint ((integrable_law_iff hqm).2 hoi) hD
  rw [hDD] at hmix
  linarith

end Slice

/-! ## E. Interactions of positive type -/

section Positive

variable {w : Pos d → ℝ} (hw : IsPositiveType w) (hwm : Measurable w)

include hw hwm

/-- Atoms against a cloud with the distribution `R` and charge `c`, averaged over a gas in which every
atom has the distribution `Q`. -/
theorem atoms_ge {L : Measure (Fin n → Pos d)} [IsProbabilityMeasure L] {Q R : Measure (Pos d)}
    [IsProbabilityMeasure R]
    (hQ : ∀ (i : Fin n) (U : Pos d → ℝ), Measurable U → ∫ X, U (X i) ∂L = ∫ x, U x ∂Q) (c : ℝ) :
    0 ≤ ∫ X, ∑ i, ∑ j, w (X i - X j) ∂L - 2 * c * (n * ∫ x, ∫ y, w (x - y) ∂R ∂Q) +
      c ^ 2 * ∫ z, w (z.1 - z.2) ∂(R.prod R) := by
  have hU : Measurable fun x => ∫ y, w (x - y) ∂R :=
    ((hwm.comp measurable_sub).stronglyMeasurable.integral_prod_right' (ν := R)).measurable
  have hUb : ∀ x, |∫ y, w (x - y) ∂R| ≤ w 0 := fun x => by
    have h : ‖∫ y, w (x - y) ∂R‖ ≤ ∫ _, w 0 ∂R := norm_integral_le_of_norm_le
      (integrable_const (w 0)) (Eventually.of_forall fun y => hw.abs_le (x - y))
    simpa using h
  have i1 : Integrable (fun X : Fin n → Pos d => ∑ i, ∑ j, w (X i - X j)) L :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_of_bdd (hwm.comp (by fun_prop)) fun X => hw.abs_le _
  have i2 : ∀ i : Fin n, Integrable (fun X : Fin n → Pos d => ∫ y, w (X i - y) ∂R) L := fun i =>
    integrable_of_bdd (hU.comp (measurable_pi_apply i)) fun X => hUb _
  have i3 := (integrable_finsetSum univ fun i _ => i2 i).const_mul (2 * c)
  have h := integral_nonneg (μ := L) fun X => hw.nonneg_against hwm R X c
  have i4 : Integrable (fun X : Fin n → Pos d => ∑ i, ∑ j, w (X i - X j) -
      2 * c * ∑ i, ∫ y, w (X i - y) ∂R) L := i1.sub i3
  rw [integral_add i4 (integrable_const _), integral_sub i1 i3, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_finsetSum _ fun i _ => i2 i] at h
  simpa only [hQ _ _ hU, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h

variable {V : Pos d → ℝ} {Φ : (Fin n → Pos d) → ℂ} (h : IsGas V Φ) (h1 : ∫ X, ‖Φ X‖ ^ 2 = 1)

include h h1

/-- The sum over all pairs, in terms of one pair. -/
theorem integral_pairs {i j : Fin n} (hij : i ≠ j) : ∫ X, ∑ i, ∑ j, w (X i - X j) ∂(law Φ) =
    n * w 0 + n * (n - 1) * ∫ X, w (X i - X j) * ‖Φ X‖ ^ 2 := by
  have hL := isProbabilityMeasure_law h1
  have i1 : ∀ i j : Fin n, Integrable (fun X : Fin n → Pos d => w (X i - X j)) (law Φ) := fun i j =>
    integrable_of_bdd (hwm.comp (by fun_prop)) fun X => hw.abs_le _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j]
  have e : ∀ a : Fin n, ∫ X, ∑ b, w (X a - X b) ∂(law Φ) =
      w 0 + (n - 1) * ∫ X, w (X i - X j) * ‖Φ X‖ ^ 2 := fun a => by
    rw [integral_finsetSum _ fun j _ => i1 a j, ← sum_erase_add _ _ (mem_univ a)]
    have e2 : ∀ b ∈ univ.erase a, ∫ X, w (X a - X b) ∂(law Φ) =
        ∫ X, w (X i - X j) * ‖Φ X‖ ^ 2 := fun b hb => by
      rw [integral_law h.measurable]
      exact integral_two h (fun x y => w (x - y)) (ne_of_mem_erase hb).symm hij
    rw [sum_congr rfl e2, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pred a.pos]
    simp only [sub_self, integral_const, probReal_univ, one_smul]
    ring
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The repulsion between two atoms of a gas is at least that of their clouds**, up to
`w(0)/(n - 1)`. -/
theorem pair_ge {i j : Fin n} (hij : i ≠ j) (hn : 2 ≤ n) :
    ∫ z, w (z.1 - z.2) ∂(((law Φ).map fun X => X i).prod ((law Φ).map fun X => X i)) -
      w 0 / (n - 1) ≤ ∫ X, w (X i - X j) * ‖Φ X‖ ^ 2 := by
  have hL := isProbabilityMeasure_law h1
  set Q := (law Φ).map fun X => X i
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).2 hL
  have h2 := atoms_ge hw hwm (L := law Φ) (Q := Q) (R := Q) (fun a U hU => by
    rw [integral_marginal h.measurable i hU, integral_law h.measurable]
    exact integral_atom h U a i) n
  have hD := hw.integral_nonneg_self hwm Q
  rw [integral_pairs hw hwm h h1 hij,
    ← integral_prod (fun z : Pos d × Pos d => w (z.1 - z.2))
      (integrable_of_bdd (hwm.comp measurable_sub) fun z => hw.abs_le _)] at h2
  set D := ∫ z, w (z.1 - z.2) ∂(Q.prod Q)
  set W := ∫ X, w (X i - X j) * ‖Φ X‖ ^ 2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < n - 1 := by linarith
  have h4 : 0 ≤ (n : ℝ) * (w 0 + (n - 1) * W - n * D) := by nlinarith
  have h5 := nonneg_of_mul_nonneg_right h4 (by linarith)
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h3]
  nlinarith

end Positive

/-! ## F. Repulsion only -/

/-- **`N` atoms with an interaction of positive type.** No state has a lower energy per atom than
`e - w(0)/(2(N - 1))`, with `e` any lower bound for the energy of a condensate. -/
theorem energy_ge_positive {w : Pos d → ℝ} (hw : IsPositiveType w) (hwm : Measurable w) {m : ℝ}
    (hm : 0 < m) {V : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x) {e : ℝ} (he : IsHartreeBound m V w e)
    {Φ : (Fin (n + 1) → Pos d) → ℂ} (h : IsGas V Φ) (h1 : ∫ X, ‖Φ X‖ ^ 2 = 1) {j : Fin (n + 1)}
    (hj : 0 ≠ j) :
    e - w 0 / (2 * n) ≤ oneBodyAt m V 0 Φ + 1 / 2 * ∫ X, w (X 0 - X j) * ‖Φ X‖ ^ 2 := by
  have hn : 2 ≤ n + 1 := by have := j.2; have := Fin.val_ne_of_ne hj; simp at this; omega
  have h2 := mixture_ge_gas h hwm hw.abs_le hm hV he h1
  have h3 := pair_ge hw hwm h h1 hj hn
  push_cast at h3
  rw [add_sub_cancel_right] at h3
  have h4 : w 0 / (2 * n) = 1 / 2 * (w 0 / n) := by rw [mul_comm, ← div_div]; ring
  rw [h4]
  linarith

/-! ## G. Two groups of atoms -/

section Groups

variable {w₁ w₂ : Pos d → ℝ} (hw₁ : IsPositiveType w₁) (hm₁ : Measurable w₁) (hw₂ : IsPositiveType w₂)
  (hm₂ : Measurable w₂)

/-- Interaction energy per atom of the group `X`, with the attraction `w₂` counted between the groups
and put back as a repulsion among the `Y`. -/
noncomputable def groupEnergy (w₁ w₂ : Pos d → ℝ) (j : Fin (n + 1)) (X : Fin (n + 1) → Pos d)
    (Y : Fin k → Pos d) : ℝ :=
  1 / 2 * w₁ (X 0 - X j) - 1 / k * ∑ l, w₂ (X 0 - Y l) +
    1 / 2 * (1 / k) ^ 2 * ∑ l, ∑ l', w₂ (Y l - Y l')

include hw₁ hw₂ in
theorem abs_groupEnergy_le (hk : 0 < k) (j : Fin (n + 1)) (X : Fin (n + 1) → Pos d)
    (Y : Fin k → Pos d) : |groupEnergy w₁ w₂ j X Y| ≤ w₁ 0 + 2 * w₂ 0 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 := hw₁.abs_le (X 0 - X j)
  have h2 : |∑ l, w₂ (X 0 - Y l)| ≤ k * w₂ 0 :=
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun l _ => hw₂.abs_le _).trans_eq (by simp)
  have h3 : |∑ l, ∑ l', w₂ (Y l - Y l')| ≤ k * (k * w₂ 0) :=
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans <|
      sum_le_sum fun l' _ => hw₂.abs_le _).trans_eq (by simp)
  have h4 : |1 / (k : ℝ) * ∑ l, w₂ (X 0 - Y l)| ≤ w₂ 0 := by
    rw [abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hk']; exact h2
  have h5 : |1 / 2 * (1 / (k : ℝ)) ^ 2 * ∑ l, ∑ l', w₂ (Y l - Y l')| ≤ 1 / 2 * w₂ 0 := by
    rw [abs_mul, abs_of_pos (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact h3.trans_eq (by ring)
  have h6 := hw₁.zero_nonneg
  have h7 := hw₂.zero_nonneg
  rw [abs_le] at *
  rw [groupEnergy]
  constructor <;> linarith

include hm₁ hm₂ in
theorem measurable_groupEnergy (j : Fin (n + 1)) :
    Measurable fun p : (Fin (n + 1) → Pos d) × (Fin k → Pos d) => groupEnergy w₁ w₂ j p.1 p.2 := by
  unfold groupEnergy
  refine ((Measurable.const_mul (hm₁.comp (by fun_prop)) _).sub
    ((Finset.measurable_fun_sum _ fun l _ => hm₂.comp (by fun_prop)).const_mul _)).add
    ((Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun l' _ =>
      hm₂.comp (by fun_prop)).const_mul _)

variable {m : ℝ} (hm : 0 < m) {V : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x) {e : ℝ}
  (he : IsHartreeBound m V (fun x => w₁ x - w₂ x) e)

include hw₁ hm₁ hw₂ hm₂ hm hV he

/-- The atoms at `X`, for fixed `Y`. -/
theorem group_ge_one (hk : 0 < k) {Φ : (Fin (n + 1) → Pos d) → ℂ} (h : IsGas V Φ)
    (h1 : ∫ X, ‖Φ X‖ ^ 2 = 1) {j : Fin (n + 1)} (hj : 0 ≠ j) (Y : Fin k → Pos d) :
    e - w₁ 0 / (2 * n) ≤ oneBodyAt m V 0 Φ + ∫ X, groupEnergy w₁ w₂ j X Y * ‖Φ X‖ ^ 2 := by
  have hn : 2 ≤ n + 1 := by have := j.2; have := Fin.val_ne_of_ne hj; simp at this; omega
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hL := isProbabilityMeasure_law h1
  have h2 := mixture_ge_gas h (w := fun x => w₁ x - w₂ x) (hm₁.sub hm₂) (C := w₁ 0 + w₂ 0)
    (fun x => (abs_sub _ _).trans (add_le_add (hw₁.abs_le x) (hw₂.abs_le x))) hm hV he h1
  have h3 := pair_ge hw₁ hm₁ h h1 hj hn
  push_cast at h3
  rw [add_sub_cancel_right] at h3
  set Q := (law Φ).map fun X => X 0
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).2 hL
  have h4 := hw₂.nonneg_against hm₂ Q Y k
  have i1 : Integrable (fun X : Fin (n + 1) → Pos d => w₁ (X 0 - X j)) (law Φ) :=
    integrable_of_bdd (hm₁.comp (by fun_prop)) fun X => hw₁.abs_le _
  have i2 : ∀ l, Integrable (fun X : Fin (n + 1) → Pos d => w₂ (X 0 - Y l)) (law Φ) := fun l =>
    integrable_of_bdd (hm₂.comp (by fun_prop)) fun X => hw₂.abs_le _
  have e1 : ∫ X, groupEnergy w₁ w₂ j X Y * ‖Φ X‖ ^ 2 =
      1 / 2 * (∫ X, w₁ (X 0 - X j) * ‖Φ X‖ ^ 2) - 1 / k * ∑ l, ∫ y, w₂ (Y l - y) ∂Q +
        1 / 2 * (1 / k) ^ 2 * ∑ l, ∑ l', w₂ (Y l - Y l') := by
    rw [← integral_law h.measurable, ← integral_law h.measurable]
    simp only [groupEnergy]
    have i3 := (integrable_finsetSum univ fun l _ => i2 l).const_mul (1 / (k : ℝ))
    have i4 : Integrable (fun X : Fin (n + 1) → Pos d => 1 / 2 * w₁ (X 0 - X j) -
        1 / (k : ℝ) * ∑ l, w₂ (X 0 - Y l)) (law Φ) := (i1.const_mul _).sub i3
    rw [integral_add i4 (integrable_const _), integral_sub (i1.const_mul _) i3, integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun l _ => i2 l, integral_const, probReal_univ,
      one_smul]
    congr 3
    refine sum_congr rfl fun l _ => ?_
    rw [integral_marginal h.measurable 0 (U := fun y => w₂ (Y l - y))
      (hm₂.comp (measurable_const.sub measurable_id)), integral_law h.measurable]
    exact integral_congr_ae (Eventually.of_forall fun X => by simp only [hw₂.symm (X 0)])
  have e2 : ∫ z, (w₁ (z.1 - z.2) - w₂ (z.1 - z.2)) ∂(Q.prod Q) =
      ∫ z, w₁ (z.1 - z.2) ∂(Q.prod Q) - ∫ z, w₂ (z.1 - z.2) ∂(Q.prod Q) :=
    integral_sub (integrable_of_bdd (hm₁.comp measurable_sub) fun z => hw₁.abs_le _)
      (integrable_of_bdd (hm₂.comp measurable_sub) fun z => hw₂.abs_le _)
  rw [e2] at h2
  rw [e1]
  have h5 : w₁ 0 / (2 * n) = 1 / 2 * (w₁ 0 / n) := by rw [mul_comm, ← div_div]; ring
  have h6 : 0 ≤ 1 / 2 * (1 / (k : ℝ)) ^ 2 * (∑ l, ∑ l', w₂ (Y l - Y l') -
      2 * k * ∑ l, ∫ y, w₂ (Y l - y) ∂Q + k ^ 2 * ∫ z, w₂ (z.1 - z.2) ∂(Q.prod Q)) :=
    mul_nonneg (by positivity) h4
  have h7 : 1 / 2 * (1 / (k : ℝ)) ^ 2 * (∑ l, ∑ l', w₂ (Y l - Y l') -
      2 * k * ∑ l, ∫ y, w₂ (Y l - y) ∂Q + k ^ 2 * ∫ z, w₂ (z.1 - z.2) ∂(Q.prod Q)) =
      1 / 2 * (1 / (k : ℝ)) ^ 2 * ∑ l, ∑ l', w₂ (Y l - Y l') -
        1 / k * ∑ l, ∫ y, w₂ (Y l - y) ∂Q + 1 / 2 * ∫ z, w₂ (z.1 - z.2) ∂(Q.prod Q) := by
    field_simp
  rw [h7] at h6
  rw [h5]
  linarith

/-- The same for a wave function of any norm. -/
theorem group_ge (hk : 0 < k) {Φ : (Fin (n + 1) → Pos d) → ℂ} (h : IsGas V Φ) {j : Fin (n + 1)}
    (hj : 0 ≠ j) (Y : Fin k → Pos d) :
    (e - w₁ 0 / (2 * n)) * ∫ X, ‖Φ X‖ ^ 2 ≤
      oneBodyAt m V 0 Φ + ∫ X, groupEnergy w₁ w₂ j X Y * ‖Φ X‖ ^ 2 := by
  set S := ∫ X, ‖Φ X‖ ^ 2 with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | h0
  · have h2 := (integral_eq_zero_iff_of_nonneg (fun X => sq_nonneg _) h.density).1 h0.symm
    have h3 : ∫ X, groupEnergy w₁ w₂ j X Y * ‖Φ X‖ ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h2] with X hX
      simp only [Pi.zero_apply] at hX ⊢
      rw [hX, mul_zero]
    rw [← h0, h3, mul_zero, add_zero]
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun X => gradSq_nonneg _ _))
      (integral_nonneg fun X => mul_nonneg (hV _) (sq_nonneg _))
  · have hc : ‖(((√S)⁻¹ : ℝ) : ℂ)‖ ^ 2 = S⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hS0]
    have h2 := group_ge_one hw₁ hm₁ hw₂ hm₂ hm hV he hk (h.const_mul (((√S)⁻¹ : ℝ) : ℂ)) (by
      simp only [norm_mul, mul_pow, integral_const_mul, hc]
      exact inv_mul_cancel₀ h0.ne') hj Y
    rw [oneBodyAt_const_mul h, hc] at h2
    simp only [norm_mul, mul_pow, hc, mul_left_comm _ S⁻¹, integral_const_mul] at h2
    rw [← mul_add, le_inv_mul_iff₀ h0] at h2
    rwa [mul_comm]

end Groups

section Append

variable {V : Pos d → ℝ} {Ψ : (Fin (n + k) → Pos d) → ℂ}

theorem update_append (X : Fin n → Pos d) (Y : Fin k → Pos d) (i : Fin n) (y : Pos d) :
    Function.update (Fin.append X Y) (Fin.castAdd k i) y =
      Fin.append (Function.update X i y) Y := by
  ext a b
  refine congrFun ?_ b
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a
  · rw [Fin.append_left]
    by_cases h : a = i
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne fun h2 => h (Fin.castAdd_injective _ _ h2),
        Fin.append_left]
  · rw [Fin.append_right, Function.update_of_ne, Fin.append_right]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega

theorem gradSqAt_append (Ψ : (Fin (n + k) → Pos d) → ℂ) (i : Fin n) (X : Fin n → Pos d)
    (Y : Fin k → Pos d) : gradSqAt i (fun X => Ψ (Fin.append X Y)) X =
      gradSqAt (Fin.castAdd k i) Ψ (Fin.append X Y) := by
  simp only [gradSqAt, update_append, Fin.append_left]

/-- Fubini for the two groups. -/
theorem integral_append {F : (Fin (n + k) → Pos d) → ℝ} (hF : Integrable F) :
    (∀ᵐ Y : Fin k → Pos d, Integrable fun X : Fin n → Pos d => F (Fin.append X Y)) ∧
    Integrable (fun Y : Fin k → Pos d => ∫ X : Fin n → Pos d, F (Fin.append X Y)) ∧
      ∫ Y : Fin k → Pos d, ∫ X : Fin n → Pos d, F (Fin.append X Y) = ∫ Z, F Z := by
  have h1 := (measurePreserving_appendE (d := d) (n := n) (k := k)).integrable_comp_emb
    (appendE d n k).measurableEmbedding |>.2 hF
  have h2 := (measurePreserving_appendE (d := d) (n := n) (k := k)).integral_comp' F
  simp only [Function.comp_def, appendE_apply] at h1 h2
  rw [Measure.volume_eq_prod] at h1 h2
  exact ⟨h1.prod_left_ae, h1.integral_prod_right, by rw [← h2, integral_prod_symm _ h1]⟩

theorem ae_isGas_append (h : IsGas V Ψ) :
    ∀ᵐ Y : Fin k → Pos d, IsGas V fun X : Fin n → Pos d => Ψ (Fin.append X Y) := by
  filter_upwards [(integral_append h.density).1,
    ae_all_iff.2 fun i : Fin n => (integral_append (h.kinetic (Fin.castAdd k i))).1,
    ae_all_iff.2 fun i : Fin n => (integral_append (h.potential (Fin.castAdd k i))).1]
    with Y h1 h2 h3
  refine ⟨fun σ X => ?_, h1, fun i X => ?_, fun i => ?_, fun i => ?_⟩
  · have e : Fin.append (X ∘ σ) Y = Fin.append X Y ∘
        finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ 1) := by
      ext a b
      refine congrFun ?_ b
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
        simp [Equiv.permCongr_apply]
    rw [e, h.symm]
  · have h4 := h.diff (Fin.castAdd k i) (Fin.append X Y)
    simpa only [update_append] using h4
  · refine (h2 i).congr (Eventually.of_forall fun X => (gradSqAt_append Ψ i X Y).symm)
  · simpa only [Fin.append_left] using h3 i

end Append

/-- **`N = n + 1 + k` atoms, repulsion `w₁` and attraction `w₂`.** No state has a lower energy per atom
than `e - w₁(0)/(2n) - w₂(0)/k`, with `e` any lower bound for the energy of a condensate. -/
theorem energy_ge {w₁ w₂ : Pos d → ℝ} (hw₁ : IsPositiveType w₁) (hm₁ : Measurable w₁)
    (hw₂ : IsPositiveType w₂) (hm₂ : Measurable w₂) {m : ℝ} (hm : 0 < m) {V : Pos d → ℝ}
    (hV : ∀ x, 0 ≤ V x) {e : ℝ} (he : IsHartreeBound m V (fun x => w₁ x - w₂ x) e) (hn : 0 < n)
    (hk : 0 < k) {Ψ : (Fin (n + 1 + k) → Pos d) → ℂ} (h : IsGas V Ψ) (h1 : ∫ X, ‖Ψ X‖ ^ 2 = 1)
    {i j : Fin (n + 1 + k)} (hij : i ≠ j) :
    e - w₁ 0 / (2 * n) - w₂ 0 / k ≤
      oneBodyAt m V i Ψ + 1 / 2 * ∫ X, (w₁ (X i - X j) - w₂ (X i - X j)) * ‖Ψ X‖ ^ 2 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hL := isProbabilityMeasure_law h1
  set o : Fin (n + 1) := 0
  set j₁ : Fin (n + 1) := Fin.last n
  have hj₁ : o ≠ j₁ := by
    intro h2; have := congrArg Fin.val h2; simp [o, j₁] at this; omega
  set G : (Fin (n + 1 + k) → Pos d) → ℝ := fun Z => groupEnergy w₁ w₂ j₁
    (fun a => Z (Fin.castAdd k a)) fun l => Z (Fin.natAdd (n + 1) l) with hG
  have hGm : Measurable G := (measurable_groupEnergy hm₁ hm₂ j₁).comp
    (f := fun Z : Fin (n + 1 + k) → Pos d =>
      ((fun a => Z (Fin.castAdd k a)), fun l => Z (Fin.natAdd (n + 1) l))) (by fun_prop)
  have hGi := integrable_mul_density h.density hGm fun Z => abs_groupEnergy_le hw₁ hw₂ hk j₁ _ _
  obtain ⟨-, a1, a2⟩ := integral_append h.density
  obtain ⟨-, b1, b2⟩ := integral_append (h.kinetic (Fin.castAdd k o))
  obtain ⟨-, c1, c2⟩ := integral_append (h.potential (Fin.castAdd k o))
  obtain ⟨-, g1, g2⟩ := integral_append hGi
  simp only [Fin.append_left, hG, Fin.append_right] at c1 c2 g1 g2
  -- average over `Y`
  have h2 : e - w₁ 0 / (2 * n) ≤ oneBodyAt m V (Fin.castAdd k o) Ψ + ∫ Z, G Z * ‖Ψ Z‖ ^ 2 := by
    have b3 : Integrable fun Y : Fin k → Pos d =>
        ℏ ^ 2 / (2 * m) * (∫ X, gradSqAt (Fin.castAdd k o) Ψ (Fin.append X Y)) +
          ∫ X, V (X o) * ‖Ψ (Fin.append X Y)‖ ^ 2 := (b1.const_mul _).add c1
    have h3 := integral_mono_ae (a1.const_mul (e - w₁ 0 / (2 * n))) (b3.add g1) (by
        filter_upwards [ae_isGas_append h] with Y hY
        have h4 := group_ge hw₁ hm₁ hw₂ hm₂ hm hV he hk hY hj₁ Y
        simp only [oneBodyAt, gradSqAt_append] at h4
        exact h4)
    simp only [Pi.add_apply] at h3
    rw [integral_const_mul, a2, h1, mul_one,
      integral_add b3 g1,
      integral_add (b1.const_mul (ℏ ^ 2 / (2 * m))) c1, integral_const_mul, b2, c2, g2] at h3
    exact h3
  -- all pairs are alike
  set W₁ := ∫ X, w₁ (X i - X j) * ‖Ψ X‖ ^ 2 with hW₁
  set W₂ := ∫ X, w₂ (X i - X j) * ‖Ψ X‖ ^ 2 with hW₂
  have i1 : ∀ a b, Integrable (fun Z : Fin (n + 1 + k) → Pos d => w₁ (Z a - Z b)) (law Ψ) :=
    fun a b => integrable_of_bdd (hm₁.comp (by fun_prop)) fun X => hw₁.abs_le _
  have i2 : ∀ a b, Integrable (fun Z : Fin (n + 1 + k) → Pos d => w₂ (Z a - Z b)) (law Ψ) :=
    fun a b => integrable_of_bdd (hm₂.comp (by fun_prop)) fun X => hw₂.abs_le _
  have p1 : ∀ a b, a ≠ b → ∫ Z, w₁ (Z a - Z b) ∂(law Ψ) = W₁ := fun a b hab => by
    rw [integral_law h.measurable]; exact integral_two h (fun x y => w₁ (x - y)) hab hij
  have p2 : ∀ a b, a ≠ b → ∫ Z, w₂ (Z a - Z b) ∂(law Ψ) = W₂ := fun a b hab => by
    rw [integral_law h.measurable]; exact integral_two h (fun x y => w₂ (x - y)) hab hij
  have q1 : ∀ l : Fin k, Fin.castAdd k o ≠ Fin.natAdd (n + 1) l := fun l hl => by
    have := congrArg Fin.val hl; simp [o] at this; omega
  have hW : W₂ ≤ w₂ 0 := by
    rw [← p2 i j hij]
    have h3 := integral_mono (i2 i j) (integrable_const (w₂ 0)) fun Z => (le_abs_self _).trans
      (hw₂.abs_le (Z i - Z j))
    simpa using h3
  have hW' : -w₂ 0 ≤ W₂ := by
    rw [← p2 i j hij]
    have h3 := integral_mono (integrable_const (-w₂ 0)) (i2 i j) fun Z =>
      (abs_le.1 (hw₂.abs_le (Z i - Z j))).1
    simpa using h3
  have e1 : ∫ Z, G Z * ‖Ψ Z‖ ^ 2 =
      1 / 2 * W₁ - W₂ + 1 / 2 * (1 / k) ^ 2 * (k * (w₂ 0 + (k - 1) * W₂)) := by
    rw [← integral_law h.measurable]
    simp only [hG, groupEnergy]
    have r1 := (i1 (Fin.castAdd k o) (Fin.castAdd k j₁)).const_mul (1 / 2)
    have r2 := (integrable_finsetSum univ fun l _ =>
      i2 (Fin.castAdd k o) (Fin.natAdd (n + 1) l)).const_mul (1 / (k : ℝ))
    have r3 := (integrable_finsetSum univ fun l _ => integrable_finsetSum univ fun l' _ =>
      i2 (Fin.natAdd (n + 1) l) (Fin.natAdd (n + 1) l')).const_mul (1 / 2 * (1 / (k : ℝ)) ^ 2)
    have r5 : Integrable (fun Z : Fin (n + 1 + k) → Pos d =>
        1 / 2 * w₁ (Z (Fin.castAdd k o) - Z (Fin.castAdd k j₁)) - 1 / (k : ℝ) *
          ∑ l, w₂ (Z (Fin.castAdd k o) - Z (Fin.natAdd (n + 1) l))) (law Ψ) := r1.sub r2
    rw [integral_add r5 r3, integral_sub r1 r2, integral_const_mul, integral_const_mul,
      integral_const_mul, p1 _ _ fun h3 => hj₁ (Fin.castAdd_injective _ _ h3),
      integral_finsetSum _ fun l _ => i2 _ _, sum_congr rfl fun l _ => p2 _ _ (q1 l),
      integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => i2 _ _]
    have r4 : ∀ l : Fin k, ∫ Z, ∑ l', w₂ (Z (Fin.natAdd (n + 1) l) - Z (Fin.natAdd (n + 1) l'))
        ∂(law Ψ) = w₂ 0 + (k - 1) * W₂ := fun l => by
      rw [integral_finsetSum _ fun l' _ => i2 _ _, ← sum_erase_add _ _ (mem_univ l),
        sum_congr rfl fun l' hl' => p2 _ _ fun h3 =>
          (ne_of_mem_erase hl').symm (Fin.natAdd_injective _ _ h3), sum_const,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pred hk]
      simp only [sub_self, integral_const, probReal_univ, one_smul]
      ring
    simp only [r4, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have e2 : ∫ X, (w₁ (X i - X j) - w₂ (X i - X j)) * ‖Ψ X‖ ^ 2 = W₁ - W₂ := by
    rw [← integral_law h.measurable (fun X => w₁ (X i - X j) - w₂ (X i - X j)),
      integral_sub (i1 i j) (i2 i j), p1 i j hij, p2 i j hij]
  rw [oneBodyAt_eq h m (Fin.castAdd k o) i, e1] at h2
  rw [e2]
  have h3 : 1 / 2 * (1 / (k : ℝ)) ^ 2 * (k * (w₂ 0 + (k - 1) * W₂)) =
      1 / 2 * W₂ + (w₂ 0 - W₂) / (2 * k) := by field_simp; ring
  have h4 : (w₂ 0 - W₂) / (2 * k) ≤ w₂ 0 / k := by
    rw [div_le_div_iff₀ (by positivity) hk']
    nlinarith
  rw [h3] at h2
  linarith

/-! ## H. The limit -/

/-- The energy of `N` bosons with the interaction `w/(N - 1)`, in terms of one atom and one pair. -/
theorem manyEnergy_eq {V w : Pos d → ℝ} {Ψ : (Fin n → Pos d) → ℂ} (h : IsGas V Ψ) (m : ℝ)
    {i j : Fin n} (hij : i ≠ j) (hn : 2 ≤ n) : manyEnergy m V (fun x => w x / (n - 1)) Ψ =
      n * (oneBodyAt m V i Ψ + 1 / 2 * ∫ X, w (X i - X j) * ‖Ψ X‖ ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h1 : ∀ a, ∀ b ∈ univ.erase a, ∫ X, w (X a - X b) / ((n : ℝ) - 1) * ‖Ψ X‖ ^ 2 =
      (∫ X, w (X i - X j) * ‖Ψ X‖ ^ 2) / (n - 1) := fun a b hb => by
    rw [integral_two h (fun x y => w (x - y) / ((n : ℝ) - 1)) (ne_of_mem_erase hb).symm hij,
      ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun X => by simp only; ring)
  have h2 : ∑ a, (ℏ ^ 2 / (2 * m) * ∫ X, gradSqAt a Ψ X) + ∑ a, (∫ X, V (X a) * ‖Ψ X‖ ^ 2) =
      n * oneBodyAt m V i Ψ := by
    rw [← sum_add_distrib]
    have h3 : ∀ a, ℏ ^ 2 / (2 * m) * (∫ X, gradSqAt a Ψ X) + ∫ X, V (X a) * ‖Ψ X‖ ^ 2 =
        oneBodyAt m V i Ψ := fun a => oneBodyAt_eq h m a i
    simp only [h3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [manyEnergy, h2]
  simp only [sum_congr rfl (h1 _), sum_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_pred (by omega)]
  field_simp

/-- The lowest energy of a condensate, per atom, with the interaction `w/(N - 1)`. -/
noncomputable def hartreeEnergy (m : ℝ) (V w : Pos d → ℝ) : ℝ :=
  sInf {E | ∃ ψ, IsOneState V w ψ ∧ oneBody m V ψ + 1 / 2 * pairEnergy w ψ = E}

section Limit

variable {w₁ w₂ : Pos d → ℝ} (hw₁ : IsPositiveType w₁) (hm₁ : Measurable w₁) (hw₂ : IsPositiveType w₂)
  (hm₂ : Measurable w₂) {m : ℝ} (hm : 0 < m) {V : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x)

theorem bddBelow_hartree {w : Pos d → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) {m : ℝ}
    (hm : 0 < m) {V : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x) :
    BddBelow {E | ∃ ψ, IsOneState V w ψ ∧ oneBody m V ψ + 1 / 2 * pairEnergy w ψ = E} := by
  refine ⟨-(1 / 2 * C), ?_⟩
  rintro _ ⟨ψ, h, rfl⟩
  have h1 := abs_pairing_le hC h.integrable h.integrable
  rw [h.norm, mul_one, mul_one, pairing_self, abs_le] at h1
  have h2 := oneBody_nonneg hm hV ψ
  linarith

theorem isHartreeBound_hartreeEnergy {w : Pos d → ℝ} (hwm : Measurable w) {C : ℝ}
    (hC : ∀ x, |w x| ≤ C) {m : ℝ} (hm : 0 < m) {V : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x) :
    IsHartreeBound m V w (hartreeEnergy m V w) := fun ψ h =>
  csInf_le (bddBelow_hartree hwm hC hm hV) ⟨ψ, h, rfl⟩

include hw₁ hw₂ in
theorem abs_sub_le' (x : Pos d) : |w₁ x - w₂ x| ≤ w₁ 0 + w₂ 0 :=
  (abs_sub _ _).trans (add_le_add (hw₁.abs_le x) (hw₂.abs_le x))

/-- `N` atoms in one state have `N` times the Hartree energy. -/
theorem product_mem_energies {N : ℕ} {w : Pos d → ℝ} (hwm : Measurable w) (hN : (N : ℝ) - 1 ≠ 0)
    {m : ℝ} {V : Pos d → ℝ} {ψ : Pos d → ℂ} (h : IsOneState V w ψ) :
    (N : ℝ) * (oneBody m V ψ + 1 / 2 * pairEnergy w ψ) ∈ energies N m V fun x => w x / (N - 1) := by
  have h2 : IsOneState V (fun x => w x / ((N : ℝ) - 1)) ψ :=
    ⟨h.norm, h.diff, h.kinetic, h.potential, by
      refine (h.interaction.div_const ((N : ℝ) - 1)).congr (Eventually.of_forall fun z => ?_)
      simp only
      ring⟩
  refine ⟨_, isState_product (hwm.div_const _) h2, ?_⟩
  rw [manyEnergy_product h.diff h.norm m V (hwm.div_const _)]
  have h4 : pairEnergy (fun x => w x / ((N : ℝ) - 1)) ψ = pairEnergy w ψ / ((N : ℝ) - 1) := by
    rw [pairEnergy, pairEnergy, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  rw [h4]
  field_simp

/-- **The lowest energy of `N = n + 1` atoms with an interaction of positive type**: within
`w(0)/(2(N - 1))` per atom of the condensate's. -/
theorem groundEnergy_bounds_positive {w : Pos d → ℝ} (hw : IsPositiveType w) (hwm : Measurable w)
    {m : ℝ} (hm : 0 < m) {V : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x) (hn : 0 < n)
    (hne : ∃ ψ, IsOneState V w ψ) :
    hartreeEnergy m V w - w 0 / (2 * n) ≤
      groundEnergy (n + 1) m V (fun x => w x / ((n + 1 : ℕ) - 1)) / (n + 1 : ℕ) ∧
    groundEnergy (n + 1) m V (fun x => w x / ((n + 1 : ℕ) - 1)) / (n + 1 : ℕ) ≤
      hartreeEnergy m V w := by
  have hN : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 (by omega)
  have hN1 : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
    push_cast; rw [add_sub_cancel_right]; exact Nat.cast_ne_zero.2 hn.ne'
  have hprod := fun ψ h => product_mem_energies (N := n + 1) (ψ := ψ) (m := m) (V := V) hwm hN1 h
  have hlow : ∀ E ∈ energies (n + 1) m V (fun x => w x / ((n + 1 : ℕ) - 1)),
      ((n + 1 : ℕ) : ℝ) * (hartreeEnergy m V w - w 0 / (2 * n)) ≤ E := by
    rintro _ ⟨Ψ, h, rfl⟩
    have hij : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h2; have := congrArg Fin.val h2; simp at this; omega
    rw [manyEnergy_eq (w := w) h.isGas m hij (by omega)]
    exact mul_le_mul_of_nonneg_left (energy_ge_positive hw hwm hm hV
      (isHartreeBound_hartreeEnergy hwm hw.abs_le hm hV) h.isGas h.norm hij) (Nat.cast_nonneg _)
  obtain ⟨ψ₀, h₀⟩ := hne
  constructor
  · rw [le_div_iff₀ hN, mul_comm]
    exact le_csInf ⟨_, hprod ψ₀ h₀⟩ hlow
  · refine le_csInf ⟨_, ψ₀, h₀, rfl⟩ ?_
    rintro _ ⟨ψ, h, rfl⟩
    rw [div_le_iff₀ hN, mul_comm]
    exact csInf_le ⟨_, hlow⟩ (hprod ψ h)

include hw₁ hm₁ hw₂ hm₂ hm hV

/-- Every energy of `N = n + 1 + k` atoms is above the condensate's, up to an error of order `1/N`. -/
theorem energies_ge (hn : 0 < n) (hk : 0 < k) {E : ℝ} (hE : E ∈ energies (n + 1 + k) m V
      fun x => (w₁ x - w₂ x) / ((n + 1 + k : ℕ) - 1)) :
    ((n + 1 + k : ℕ) : ℝ) * (hartreeEnergy m V (fun x => w₁ x - w₂ x) - w₁ 0 / (2 * n) - w₂ 0 / k) ≤
      E := by
  obtain ⟨Ψ, h, rfl⟩ := hE
  have hij : (⟨0, by omega⟩ : Fin (n + 1 + k)) ≠ ⟨1, by omega⟩ := by simp
  rw [manyEnergy_eq (w := fun x => w₁ x - w₂ x) h.isGas m hij (by omega)]
  exact mul_le_mul_of_nonneg_left (energy_ge hw₁ hm₁ hw₂ hm₂ hm hV
    (isHartreeBound_hartreeEnergy (w := fun x => w₁ x - w₂ x) (hm₁.sub hm₂) (abs_sub_le' hw₁ hw₂) hm hV) hn hk h.isGas h.norm
    hij) (Nat.cast_nonneg _)

/-- **The lowest energy of `N = n + 1 + k` atoms**, from both sides. -/
theorem groundEnergy_bounds (hn : 0 < n) (hk : 0 < k)
    (hne : ∃ ψ, IsOneState V (fun x => w₁ x - w₂ x) ψ) :
    hartreeEnergy m V (fun x => w₁ x - w₂ x) - w₁ 0 / (2 * n) - w₂ 0 / k ≤
      groundEnergy (n + 1 + k) m V (fun x => (w₁ x - w₂ x) / ((n + 1 + k : ℕ) - 1)) /
        (n + 1 + k : ℕ) ∧
    groundEnergy (n + 1 + k) m V (fun x => (w₁ x - w₂ x) / ((n + 1 + k : ℕ) - 1)) /
        (n + 1 + k : ℕ) ≤ hartreeEnergy m V (fun x => w₁ x - w₂ x) := by
  have hN : (0 : ℝ) < (n + 1 + k : ℕ) := Nat.cast_pos.2 (by omega)
  have hN1 : ((n + 1 + k : ℕ) : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h2 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    push_cast; linarith
  have hprod := fun ψ h => product_mem_energies (N := n + 1 + k) (ψ := ψ) (m := m) (V := V)
    (w := fun x => w₁ x - w₂ x) (hm₁.sub hm₂) hN1 h
  obtain ⟨ψ₀, h₀⟩ := hne
  constructor
  · rw [le_div_iff₀ hN, mul_comm]
    exact le_csInf ⟨_, hprod ψ₀ h₀⟩ fun E hE => energies_ge hw₁ hm₁ hw₂ hm₂ hm hV hn hk hE
  · refine le_csInf ⟨_, ψ₀, h₀, rfl⟩ ?_
    rintro _ ⟨ψ, h, rfl⟩
    rw [div_le_iff₀ hN, mul_comm]
    exact csInf_le ⟨_, fun E hE => energies_ge hw₁ hm₁ hw₂ hm₂ hm hV hn hk hE⟩ (hprod ψ h)

/-- **The mean-field limit.** For an interaction `w₁ - w₂` with both parts of positive type, the
lowest energy per atom of `N` bosons with the interaction `(w₁ - w₂)/(N - 1)` tends to the lowest
energy of a condensate. The hypothesis `hne` says that there is a state of finite energy at all. -/
theorem meanFieldLimit (hne : ∃ ψ, IsOneState V (fun x => w₁ x - w₂ x) ψ) :
    MeanFieldLimit m V fun x => w₁ x - w₂ x := by
  have hhalf : Tendsto (fun N : ℕ => N / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have t1 : Tendsto (fun N : ℕ => w₁ 0 / (2 * ((N - N / 2 - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine Tendsto.const_div_atTop (Tendsto.const_mul_atTop two_pos ?_) _
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := fun N => N / 2 - 1)
      (fun N => by omega) ?_)
    exact (tendsto_sub_atTop_nat 1).comp hhalf
  have t2 : Tendsto (fun N : ℕ => w₂ 0 / ((N / 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hhalf).const_div_atTop _
  have t3 := (tendsto_const_nhds (x := hartreeEnergy m V fun x => w₁ x - w₂ x)).sub t1 |>.sub t2
  rw [sub_zero, sub_zero] at t3
  have key : ∀ᶠ N : ℕ in atTop, hartreeEnergy m V (fun x => w₁ x - w₂ x) -
      w₁ 0 / (2 * ((N - N / 2 - 1 : ℕ) : ℝ)) - w₂ 0 / ((N / 2 : ℕ) : ℝ) ≤
        groundEnergy N m V (fun x => (w₁ x - w₂ x) / (N - 1)) / N ∧
      groundEnergy N m V (fun x => (w₁ x - w₂ x) / (N - 1)) / N ≤
        hartreeEnergy m V fun x => w₁ x - w₂ x := by
    filter_upwards [eventually_ge_atTop 4] with N hN
    have h := groundEnergy_bounds hw₁ hm₁ hw₂ hm₂ hm hV (n := N - N / 2 - 1) (k := N / 2) (by omega)
      (by omega) hne
    have e : N - N / 2 - 1 + 1 + N / 2 = N := by omega
    rwa [e] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' t3 tendsto_const_nhds (key.mono fun _ h => h.1)
    (key.mono fun _ h => h.2)

end Limit

/-- **The mean-field limit for every interaction with an integrable Fourier transform** `g`, of any
sign: `w(x) = ∫ g(k) cos(k·x) dk`. -/
theorem meanFieldLimit_cosTransform {g : Pos d → ℝ} (hg : Integrable g) {m : ℝ} (hm : 0 < m)
    {V : Pos d → ℝ} (hV : ∀ x, 0 ≤ V x) (hne : ∃ ψ, IsOneState V (cosTransform g) ψ) :
    MeanFieldLimit m V (cosTransform g) := by
  rw [funext (cosTransform_eq_sub hg)] at hne ⊢
  exact meanFieldLimit (isPositiveType_cosTransform hg.pos_part fun k => le_max_right _ _)
    (measurable_cosTransform hg.pos_part)
    (isPositiveType_cosTransform hg.neg_part fun k => le_max_right _ _)
    (measurable_cosTransform hg.neg_part) hm hV hne

end PhyslibColdAtoms.ManyAtoms
