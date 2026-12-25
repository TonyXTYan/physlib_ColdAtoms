/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OneMotion
import PhyslibColdAtoms.Scattering.OnlySolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The energy of two atoms on test functions beyond the core

## Overview

The wave functions of the relative motion are the square-integrable functions beyond the hard core. On smooth
functions that are zero except on a bounded region beyond the core, the energy is `∫ |∇ζ|² + U |ζ|²`. Lifted by a
constant it is at least `∫ |ζ|²`, and these functions come close to every wave function. So the energy fits
`EnergySpace`.

## Key results

* `testFunctions`, `Waves` : the smooth functions beyond the core, and the wave functions.
* `integral_conj_laplacian` : integration by parts, `∫ f* Δg = -∫ ∇f* · ∇g`.
* `dense_test` : test functions come close to every wave function.
* `LongTail.energyOn` : **the energy of the two atoms**.

## Hypotheses

The potential is bounded beyond the core and depends on the distance alone.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff ComplexConjugate

/-- The unit vectors along the axes. -/
noncomputable abbrev axis (i : Fin 3) : Space3 := EuclideanSpace.basisFun (Fin 3) ℝ i

/-- The smooth complex functions on space that are zero except on a bounded region beyond the radius `c`. -/
def testFunctions (c : ℝ) : Submodule ℂ (Space3 → ℂ) where
  carrier := {ζ | ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ {x | c < ‖x‖}}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := fun a f hf => ⟨contDiff_const.smul hf.1, hf.2.1.smul_left (f := fun _ => a),
    (closure_mono (Function.support_const_smul_subset a f)).trans hf.2.2⟩

section Smooth

variable {f g : Space3 → ℂ}

lemma laplacian_axes (f : Space3 → ℂ) (x : Space3) : (Δ f) x = ∑ i, fderiv ℝ (fderiv ℝ f) x (axis i) (axis i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [iteratedFDeriv_two_apply]

lemma contDiff_along (hf : ContDiff ℝ ∞ f) (v : Space3) : ContDiff ℝ ∞ fun x => fderiv ℝ f x v :=
  (hf.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const

lemma compact_along (hf : HasCompactSupport f) (v : Space3) : HasCompactSupport fun x => fderiv ℝ f x v :=
  (hf.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space3 →L[ℝ] ℂ => L v) (by simp)

lemma laplacian_axes' (hf : ContDiff ℝ ∞ f) (x : Space3) :
    (Δ f) x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (axis i)) x (axis i) := by
  rw [laplacian_axes]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x := ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

lemma continuous_laplacian_smooth (hf : ContDiff ℝ ∞ f) : Continuous (Δ f) := by
  rw [show Δ f = fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (axis i)) x (axis i) from funext (laplacian_axes' hf)]
  exact continuous_finsetSum _ fun i _ => (contDiff_along (contDiff_along hf _) _).continuous

lemma laplacian_eq_zero_outside {x : Space3} (hx : x ∉ tsupport f) : (Δ f) x = 0 := by
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [(laplacian_congr_nhds h1).self_of_nhds, laplacian_const]; rfl

/-- **Integration by parts** for the kinetic energy. -/
lemma integral_conj_laplacian (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfc : HasCompactSupport f) :
    ∫ x, conj (f x) * (Δ g) x = -∑ i, ∫ x, conj (fderiv ℝ f x (axis i)) * fderiv ℝ g x (axis i) := by
  have hcf : ContDiff ℝ ∞ fun x => conj (f x) := Complex.conjCLE.contDiff.comp hf
  have hcc : HasCompactSupport fun x => conj (f x) := hfc.comp_left (g := conj) (map_zero _)
  have hd : ∀ x v, fderiv ℝ (fun x => conj (f x)) x v = conj (fderiv ℝ f x v) := fun x v => by
    have h1 : HasFDerivAt (fun x => conj (f x)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x)) x :=
      Complex.conjCLE.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt
    rw [h1.fderiv]; rfl
  have hint : ∀ {a b : Space3 → ℂ}, Continuous a → Continuous b → HasCompactSupport a → Integrable fun x => a x * b x :=
    fun ha hb hc => (ha.mul hb).integrable_of_hasCompactSupport hc.mul_right
  simp only [laplacian_axes' hg, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hint hcf.continuous (contDiff_along (contDiff_along hg _) _).continuous hcc, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgi := contDiff_along hg (axis i)
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hint (contDiff_along hcf _).continuous hgi.continuous (compact_along hcc _))
    (hint hcf.continuous (contDiff_along hgi _).continuous hcc) (hint hcf.continuous hgi.continuous hcc)
    (fun x _ => (hcf.differentiable (by simp)) x) (fun x _ => (hgi.differentiable (by simp)) x)]
  simp only [hd]

end Smooth

/-! ## The space of wave functions beyond the core -/

/-- The space beyond the radius `c`. -/
noncomputable abbrev beyondCore (c : ℝ) : Measure Space3 := volume.restrict {x | c < ‖x‖}

/-- **The wave functions**: the square-integrable functions beyond the radius `c`. -/
noncomputable abbrev Waves (c : ℝ) : Type := Lp ℂ 2 (beyondCore c)

section Test

variable {c : ℝ}

lemma testFunctions_zero (ζ : testFunctions c) {x : Space3} (hx : x ∉ {x | c < ‖x‖}) : (ζ : Space3 → ℂ) x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (ζ.2.2.2 h)

lemma memLp_test (ζ : testFunctions c) : MemLp (ζ : Space3 → ℂ) 2 (beyondCore c) :=
  (ζ.2.1.continuous.memLp_of_hasCompactSupport ζ.2.2.1).mono_measure Measure.restrict_le_self

/-- `-Δζ + Wζ`. -/
noncomputable def energyOf (W : ℝ → ℝ) (ζ : Space3 → ℂ) (x : Space3) : ℂ := -(Δ ζ) x + W ‖x‖ * ζ x

lemma memLp_energyOf {W : ℝ → ℝ} {M : ℝ} (hW : BoundedBy W M) (ζ : testFunctions c) :
    MemLp (energyOf W ζ) 2 (beyondCore c) := by
  have h1 : MemLp (fun x => -(Δ (ζ : Space3 → ℂ)) x) 2 (beyondCore c) :=
    ((continuous_laplacian_smooth ζ.2.1).neg.memLp_of_hasCompactSupport
      (HasCompactSupport.intro ζ.2.2.1 fun x hx => by rw [Pi.neg_apply, laplacian_eq_zero_outside hx, neg_zero])).mono_measure
      Measure.restrict_le_self
  have h2 : MemLp (fun x => (W ‖x‖ : ℂ) * (ζ : Space3 → ℂ) x) 2 (beyondCore c) := by
    refine (memLp_test ζ).of_le_mul (c := M) ?_ (ae_of_all _ fun x => ?_)
    · exact (Complex.measurable_ofReal.comp (hW.meas.comp measurable_norm)).aestronglyMeasurable.mul (memLp_test ζ).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hW.abs_le _) (norm_nonneg _)
  exact h1.add h2

lemma inner_toLp {f g : Space3 → ℂ} (hf : MemLp f 2 (beyondCore c)) (hg : MemLp g 2 (beyondCore c)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, conj (f x) * g x ∂(beyondCore c) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

lemma energyOf_add (W : ℝ → ℝ) (ζ ξ : testFunctions c) :
    energyOf W ((ζ + ξ : testFunctions c) : Space3 → ℂ) = energyOf W ζ + energyOf W ξ := by
  funext x
  have h : (Δ ((ζ : Space3 → ℂ) + ξ)) x = (Δ (ζ : Space3 → ℂ)) x + (Δ (ξ : Space3 → ℂ)) x :=
    ContDiffAt.laplacian_add (ζ.2.1.contDiffAt.of_le (by simp)) (ξ.2.1.contDiffAt.of_le (by simp))
  simp only [energyOf, Submodule.coe_add, Pi.add_apply, h]; ring

lemma energyOf_smul (W : ℝ → ℝ) (a : ℂ) (ζ : testFunctions c) :
    energyOf W ((a • ζ : testFunctions c) : Space3 → ℂ) = a • energyOf W ζ := by
  funext x
  have h : (Δ (a • (ζ : Space3 → ℂ))) x = a • (Δ (ζ : Space3 → ℂ)) x := laplacian_smul a (ζ.2.1.contDiffAt.of_le (by simp))
  simp only [energyOf, Submodule.coe_smul, Pi.smul_apply, h, smul_eq_mul]; ring

/-- `∫ |∇ζ|²`. -/
noncomputable def slopeSq (ζ : Space3 → ℂ) : ℝ := ∑ i, ∫ x, ‖fderiv ℝ ζ x (axis i)‖ ^ 2

lemma inner_energyOf {W : ℝ → ℝ} {M : ℝ} (hW : BoundedBy W M) (ζ ξ : testFunctions c) :
    ⟪(memLp_test ζ).toLp _, (memLp_energyOf hW ξ).toLp _⟫_ℂ =
      (∑ i, ∫ x, conj (fderiv ℝ (ζ : Space3 → ℂ) x (axis i)) * fderiv ℝ (ξ : Space3 → ℂ) x (axis i)) +
        ∫ x, W ‖x‖ * (conj ((ζ : Space3 → ℂ) x) * (ξ : Space3 → ℂ) x) := by
  rw [inner_toLp, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [testFunctions_zero ζ hx, map_zero, zero_mul]]
  have h1 := integral_conj_laplacian ζ.2.1 ξ.2.1 ζ.2.2.1
  have hc : Continuous fun x => conj ((ζ : Space3 → ℂ) x) := Complex.continuous_conj.comp ζ.2.1.continuous
  have hs : HasCompactSupport fun x => conj ((ζ : Space3 → ℂ) x) := ζ.2.2.1.comp_left (g := conj) (map_zero _)
  have i1 : Integrable fun x => conj ((ζ : Space3 → ℂ) x) * (Δ (ξ : Space3 → ℂ)) x :=
    (hc.mul (continuous_laplacian_smooth ξ.2.1)).integrable_of_hasCompactSupport hs.mul_right
  have i2 : Integrable fun x => (W ‖x‖ : ℂ) * (conj ((ζ : Space3 → ℂ) x) * (ξ : Space3 → ℂ) x) :=
    ((hc.mul ξ.2.1.continuous).integrable_of_hasCompactSupport hs.mul_right).bdd_mul
      (Complex.measurable_ofReal.comp (hW.meas.comp measurable_norm)).aestronglyMeasurable
      (ae_of_all _ fun x => (Complex.norm_real _).trans_le (hW.abs_le _))
  have e : ∀ x, conj ((ζ : Space3 → ℂ) x) * energyOf W ξ x =
      -(conj ((ζ : Space3 → ℂ) x) * (Δ (ξ : Space3 → ℂ)) x) + W ‖x‖ * (conj ((ζ : Space3 → ℂ) x) * (ξ : Space3 → ℂ) x) :=
    fun x => by rw [energyOf]; ring
  simp only [e]
  have h2 : ∀ {a b : Space3 → ℂ}, Integrable a → Integrable b → ∫ x, (-a x + b x) = -(∫ x, a x) + ∫ x, b x := fun ha hb => by
    rw [← integral_neg]; exact integral_add ha.neg hb
  rw [h2 i1 i2, h1, neg_neg]

lemma inner_energyOf_self {W : ℝ → ℝ} {M : ℝ} (hW : BoundedBy W M) (ζ : testFunctions c) :
    ⟪(memLp_test ζ).toLp _, (memLp_energyOf hW ζ).toLp _⟫_ℂ =
      ((slopeSq ζ + ∫ x, W ‖x‖ * ‖(ζ : Space3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [inner_energyOf hW, slopeSq]
  simp only [h]
  rw [Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => integral_ofReal
  · have h2 : ∫ x, ((W ‖x‖ * ‖(ζ : Space3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) = ((∫ x, W ‖x‖ * ‖(ζ : Space3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [← h2]; exact integral_congr_ae (ae_of_all _ fun x => (Complex.ofReal_mul _ _).symm)

lemma integral_sq_test (ζ : testFunctions c) : ‖(memLp_test ζ).toLp _‖ ^ 2 = ∫ x, ‖(ζ : Space3 → ℂ) x‖ ^ 2 := by
  have h : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 := inner_toLp (memLp_test ζ) (memLp_test ζ)
  rw [inner_self_eq_norm_sq_to_K, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [testFunctions_zero ζ hx, mul_zero]] at h1
  simp only [h] at h1
  have h2 : ∫ x, ((‖(ζ : Space3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖(ζ : Space3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [h2] at h1
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h1)

lemma integrable_sq_test (ζ : testFunctions c) : Integrable fun x => ‖(ζ : Space3 → ℂ) x‖ ^ 2 := by
  have h1 : Continuous fun x => ‖(ζ : Space3 → ℂ) x‖ ^ 2 := ζ.2.1.continuous.norm.pow 2
  exact h1.integrable_of_hasCompactSupport (HasCompactSupport.intro ζ.2.2.1 fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx]; simp)

lemma isOpen_beyond (c : ℝ) : IsOpen {x : Space3 | c < ‖x‖} := isOpen_lt continuous_const continuous_norm

/-- **Test functions come close to every wave function.** -/
lemma dense_test (c : ℝ) : DenseRange fun ζ : testFunctions c => ((memLp_test ζ).toLp _ : Waves c) := by
  obtain ⟨F, hF⟩ : ∃ F : testFunctions c →ₗ[ℂ] Waves c, ∀ ζ, F ζ = (memLp_test ζ).toLp _ :=
    ⟨{ toFun := fun ζ => (memLp_test ζ).toLp _, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
  rw [show (fun ζ : testFunctions c => ((memLp_test ζ).toLp _ : Waves c)) = F from funext fun ζ => (hF ζ).symm]
  have h1 : (LinearMap.range F).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    have h2 : ∀ᵐ x ∂(volume : Measure Space3), x ∈ {x : Space3 | c < ‖x‖} → g x = 0 := by
      refine (isOpen_beyond c).ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun ζ h1 h2 h3 => ?_
      · have : LocallyIntegrable g (beyondCore c) := (Lp.memLp g).locallyIntegrable (by norm_num)
        exact locallyIntegrableOn_of_locallyIntegrable_restrict this
      · have h4 : (fun x => (ζ x : ℂ)) ∈ testFunctions c := by
          refine ⟨Complex.ofRealCLM.contDiff.comp h1, h2.comp_left (g := ((↑) : ℝ → ℂ)) (by simp), ?_⟩
          refine (closure_mono ?_).trans h3
          exact Function.support_comp_subset (g := ((↑) : ℝ → ℂ)) (by simp) ζ
        have h5 := hg (F ⟨_, h4⟩) (LinearMap.mem_range_self F _)
        rw [hF, ← Lp.toLp_coeFn g (Lp.memLp g), inner_toLp] at h5
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x : Space3 | c < ‖x‖}) fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (h3 h), zero_smul], ← h5]
        exact integral_congr_ae (ae_of_all _ fun x => by simp)
    refine Lp.ext ?_
    filter_upwards [(ae_restrict_iff' (isOpen_beyond c).measurableSet).2 h2, Lp.coeFn_zero ℂ 2 (beyondCore c)] with x h3 h4
    rw [h3, h4]; rfl
  intro x
  have := congrArg (fun K : Submodule ℂ (Waves c) => x ∈ K) h1
  exact (this.symm ▸ Submodule.mem_top : x ∈ (LinearMap.range F).topologicalClosure)

lemma toLp_test_injective (c : ℝ) : Function.Injective fun ζ : testFunctions c => ((memLp_test ζ).toLp _ : Waves c) := by
  intro ζ ξ h
  have h1 := (MemLp.toLp_eq_toLp_iff (memLp_test ζ) (memLp_test ξ)).1 h
  have h2 : (ζ : Space3 → ℂ) =ᵐ[volume] ξ := by
    filter_upwards [(ae_restrict_iff' (isOpen_beyond c).measurableSet).1 h1] with x hx
    by_cases hb : x ∈ {x : Space3 | c < ‖x‖}
    · exact hx hb
    · rw [testFunctions_zero ζ hb, testFunctions_zero ξ hb]
  exact Subtype.ext ((Continuous.ae_eq_iff_eq volume ζ.2.1.continuous ξ.2.1.continuous).1 h2)

end Test

namespace LongTail

variable (L : LongTail)

lemma bound_nonneg : 0 ≤ L.bound := (abs_nonneg _).trans (L.boundedBy.abs_le 0)

/-- The potential, lifted until it is at least `1`. -/
noncomputable def lifted (r : ℝ) : ℝ := L.U r + (L.bound + 1)

lemma one_le_lifted (r : ℝ) : 1 ≤ L.lifted r := by
  have := (abs_le.1 (L.boundedBy.abs_le r)).1; unfold lifted; linarith

lemma lifted_boundedBy : BoundedBy L.lifted (2 * L.bound + 1) :=
  ⟨L.boundedBy.meas.add_const _, fun r => by
    rw [abs_of_nonneg (zero_le_one.trans (L.one_le_lifted r))]
    have := (abs_le.1 (L.boundedBy.abs_le r)).2; unfold lifted; linarith⟩

/-- **The energy of the two atoms** on the test functions beyond the core, lifted by a constant. -/
noncomputable def energyOn : EnergyOn (Waves L.core) (testFunctions L.core) where
  ι := { toFun := fun ζ => (memLp_test ζ).toLp _, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  T := { toFun := fun ζ => (memLp_energyOf L.lifted_boundedBy ζ).toLp _
         map_add' := fun ζ ξ => by
          rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => congrFun (energyOf_add _ ζ ξ) x)
         map_smul' := fun a ζ => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => congrFun (energyOf_smul _ a ζ) x) }
  symm ζ ξ := by
    show ⟪(memLp_energyOf L.lifted_boundedBy ζ).toLp _, (memLp_test ξ).toLp _⟫_ℂ = ⟪(memLp_test ζ).toLp _, (memLp_energyOf L.lifted_boundedBy ξ).toLp _⟫_ℂ
    rw [← inner_conj_symm, inner_energyOf L.lifted_boundedBy, inner_energyOf L.lifted_boundedBy, map_add, map_sum, ← integral_conj]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [map_mul, Complex.conj_conj]; ring)
    · exact integral_congr_ae (ae_of_all _ fun x => by simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring)
  ge_one ζ := by
    show ‖(memLp_test ζ).toLp _‖ ^ 2 ≤ (⟪(memLp_energyOf L.lifted_boundedBy ζ).toLp _, (memLp_test ζ).toLp _⟫_ℂ).re
    rw [← inner_conj_symm, inner_energyOf_self L.lifted_boundedBy, Complex.conj_ofReal, Complex.ofReal_re, integral_sq_test]
    have h1 : 0 ≤ slopeSq ζ := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
    have h2 : ∫ x, ‖(ζ : Space3 → ℂ) x‖ ^ 2 ≤ ∫ x, L.lifted ‖x‖ * ‖(ζ : Space3 → ℂ) x‖ ^ 2 := by
      refine integral_mono (integrable_sq_test ζ) ?_ fun x => ?_
      · exact (integrable_sq_test ζ).bdd_mul (L.lifted_boundedBy.meas.comp measurable_norm).aestronglyMeasurable
          (ae_of_all _ fun x => L.lifted_boundedBy.abs_le _)
      · exact le_mul_of_one_le_left (sq_nonneg _) (L.one_le_lifted _)
    linarith
  dense := dense_test L.core
  inj := toLp_test_injective L.core

end LongTail
end PhyslibColdAtoms.Scattering
