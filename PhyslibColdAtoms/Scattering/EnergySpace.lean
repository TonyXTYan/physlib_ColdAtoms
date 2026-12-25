/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The inverse of an energy that is at least one

## Overview

An energy `⟪T z, z⟫ ≥ ‖z‖²` is given on nice functions `z` that come close to every vector of a Hilbert space. The
nice functions with the energy as their norm are completed, and the completion is mapped back into the space. That
map times its adjoint is a bounded self-adjoint operator `R` with `R (T z) = z`: the inverse of the energy, with the
boundary condition that the nice functions carry (Friedrichs).

## Key results

* `EnergyOn` : an energy on nice functions.
* `EnergyOn.IsLimit` : the limits of nice functions in the energy norm.
* `EnergyOn.resolvent` : the inverse `R`, on all of the space; `resolvent_T`, `isSelfAdjoint_resolvent`,
  `denseRange_resolvent`.
* `EnergyOn.eq_resolvent` : **`T X = g` on average has exactly one solution among the limits**, `X = R g`.
-/

namespace PhyslibColdAtoms.Scattering

open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace

/-- An energy on a set of nice functions `D`, which `ι` puts into the space `H`: `T` is symmetric and at least `1`. -/
structure EnergyOn (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : Type*) [AddCommGroup D] [Module ℂ D] where
  /-- A nice function as a vector. -/
  ι : D →ₗ[ℂ] H
  /-- The energy operator on nice functions. -/
  T : D →ₗ[ℂ] H
  symm : ∀ z w, ⟪T z, ι w⟫_ℂ = ⟪ι z, T w⟫_ℂ
  ge_one : ∀ z, ‖ι z‖ ^ 2 ≤ (⟪T z, ι z⟫_ℂ).re
  dense : DenseRange ι
  inj : Function.Injective ι

namespace EnergyOn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type*} [AddCommGroup D] [Module ℂ D]
  (E : EnergyOn H D)

/-- The energy of a nice function. -/
def energy (z : D) : ℝ := (⟪E.T z, E.ι z⟫_ℂ).re

/-- Limits of nice functions in the energy norm. -/
def IsLimit (X : H) : Prop :=
  ∃ z : ℕ → D, Tendsto (fun n => E.ι (z n)) atTop (𝓝 X) ∧
    ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → ∀ m, N ≤ m → E.energy (z n - z m) ≤ ε

/-- The nice functions with the energy norm. -/
def Space (_ : EnergyOn H D) : Type _ := D

instance : AddCommGroup E.Space := inferInstanceAs (AddCommGroup D)
instance : Module ℂ E.Space := inferInstanceAs (Module ℂ D)

/-- `ι` and `T` on the nice functions with the energy norm. -/
def toH : E.Space →ₗ[ℂ] H := E.ι
/-- `T` on the nice functions with the energy norm. -/
def act : E.Space →ₗ[ℂ] H := E.T

lemma act_symm (z w : E.Space) : ⟪E.act z, E.toH w⟫_ℂ = ⟪E.toH z, E.act w⟫_ℂ := E.symm z w
lemma act_ge_one (z : E.Space) : ‖E.toH z‖ ^ 2 ≤ (⟪E.act z, E.toH z⟫_ℂ).re := E.ge_one z
lemma toH_injective : Function.Injective E.toH := E.inj

/-- The inner product from the energy. -/
@[reducible] noncomputable def core : InnerProductSpace.Core ℂ E.Space where
  inner z w := ⟪E.act z, E.toH w⟫_ℂ
  conj_inner_symm z w := by rw [inner_conj_symm, E.act_symm]
  re_inner_nonneg z := (sq_nonneg _).trans (E.act_ge_one z)
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by rw [map_smul, inner_smul_left]
  definite x h := by
    have h1 := E.act_ge_one x
    rw [h] at h1
    have h3 : ‖E.toH x‖ = 0 := by simpa using le_antisymm h1 (sq_nonneg _)
    exact E.toH_injective (by rw [norm_eq_zero.1 h3, map_zero])

noncomputable instance : NormedAddCommGroup E.Space := E.core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℂ E.Space := InnerProductSpace.ofCore E.core.toCore

lemma inner_def (z w : E.Space) : ⟪z, w⟫_ℂ = ⟪E.act z, E.toH w⟫_ℂ := rfl

lemma energy_eq (z : E.Space) : E.energy z = ‖z‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl

/-- The nice functions with the energy norm, put into `H`. -/
noncomputable def incl : E.Space →L[ℂ] H :=
  E.toH.mkContinuous 1 fun z => by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← energy_eq]; exact E.act_ge_one z

lemma incl_apply (z : E.Space) : E.incl z = E.toH z := rfl

variable [CompleteSpace H]

/-- The completed energy space, put into `H`. -/
noncomputable def incl' : UniformSpace.Completion E.Space →L[ℂ] H :=
  E.incl.extend (UniformSpace.Completion.toComplL : E.Space →L[ℂ] UniformSpace.Completion E.Space)

lemma incl'_coe (z : E.Space) : E.incl' (z : UniformSpace.Completion E.Space) = E.toH z :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) z

/-- **The inverse of the energy operator**, on all of `H`. -/
noncomputable def resolvent : H →L[ℂ] H := E.incl' ∘L ContinuousLinearMap.adjoint E.incl'

/-- The adjoint of the inclusion inverts `T`. -/
lemma adjoint_act (z : E.Space) : ContinuousLinearMap.adjoint E.incl' (E.act z) = (z : UniformSpace.Completion E.Space) := by
  refine ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine UniformSpace.Completion.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  rw [incl'_coe, UniformSpace.Completion.inner_coe, inner_def, act_symm]

lemma resolvent_act (z : E.Space) : E.resolvent (E.act z) = E.toH z := by
  show E.incl' (ContinuousLinearMap.adjoint E.incl' (E.act z)) = E.toH z
  rw [adjoint_act, incl'_coe]

lemma resolvent_T (z : D) : E.resolvent (E.T z) = E.ι z := E.resolvent_act z

lemma resolvent_symm (x y : H) : ⟪E.resolvent x, y⟫_ℂ = ⟪x, E.resolvent y⟫_ℂ := by
  simp only [resolvent, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

lemma isSelfAdjoint_resolvent : IsSelfAdjoint E.resolvent :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y => E.resolvent_symm x y

lemma denseRange_resolvent : DenseRange E.resolvent :=
  E.dense.mono (by rintro _ ⟨z, rfl⟩; exact ⟨_, E.resolvent_T z⟩)

lemma resolvent_injective : Function.Injective E.resolvent := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine E.denseRange_resolvent.eq_zero_of_inner_left (𝕜 := ℂ) fun y => ?_
  rw [← resolvent_symm, hx, inner_zero_left]

/-- A limit of nice functions in the energy norm comes from the completed energy space. -/
lemma isLimit_iff (X : H) : E.IsLimit X ↔ X ∈ range E.incl' := by
  constructor
  · rintro ⟨z, hz, hc⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℕ → E.Space, z' = z := ⟨z, rfl⟩
    have h1 : CauchySeq z' := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := hc ((ε / 2) ^ 2) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h2 : ‖z' m - z' n‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        rw [← energy_eq, hz']; exact hN m hm n hn
      rw [dist_eq_norm]
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
      exact this.trans_lt (by linarith)
    have h2 := h1.map (UniformSpace.Completion.uniformContinuous_coe E.Space)
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h2
    refine ⟨v, tendsto_nhds_unique ((E.incl'.continuous.tendsto v).comp hv) ?_⟩
    refine hz.congr fun n => ?_
    rw [Function.comp_apply, incl'_coe, hz']; rfl
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu, hv⟩ := mem_closure_iff_seq_limit.1 (UniformSpace.Completion.denseRange_coe v)
    choose z hz using hu
    refine ⟨z, ?_, fun ε hε => ?_⟩
    · refine ((E.incl'.continuous.tendsto v).comp hv).congr fun n => ?_
      rw [Function.comp_apply, ← hz n]; exact E.incl'_coe (z n)
    · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hv.cauchySeq (√ε) (Real.sqrt_pos.2 hε)
      refine ⟨N, fun n hn m hm => ?_⟩
      have h1 := hN n hn m hm
      rw [← hz n, ← hz m, dist_eq_norm, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe] at h1
      refine (E.energy_eq (z n - z m)).trans_le ?_
      calc _ ≤ (√ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
        _ = ε := Real.sq_sqrt hε.le

lemma isLimit_resolvent (g : H) : E.IsLimit (E.resolvent g) := (E.isLimit_iff _).2 ⟨_, rfl⟩

/-- **The equation `T X = g` on average has one solution among the limits**, the one of the resolvent. -/
theorem eq_resolvent {X g : H} (hX : E.IsLimit X) (h : ∀ z, ⟪E.T z, X⟫_ℂ = ⟪E.ι z, g⟫_ℂ) : X = E.resolvent g := by
  obtain ⟨v, rfl⟩ := (E.isLimit_iff _).1 hX
  have h1 : v = ContinuousLinearMap.adjoint E.incl' g := by
    refine ext_inner_left ℂ fun w => ?_
    refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun z => ?_
    calc ⟪(z : UniformSpace.Completion E.Space), v⟫_ℂ = ⟪ContinuousLinearMap.adjoint E.incl' (E.act z), v⟫_ℂ := by rw [adjoint_act]
      _ = ⟪E.act z, E.incl' v⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪E.toH z, g⟫_ℂ := h z
      _ = ⟪E.incl' z, g⟫_ℂ := by rw [incl'_coe]
      _ = _ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  exact congrArg E.incl' h1

end EnergyOn
end PhyslibColdAtoms.Scattering
