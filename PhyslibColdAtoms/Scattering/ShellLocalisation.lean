/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripRotations
import PhyslibColdAtoms.Scattering.TranslatedShell

/-!
# Localising the finite-flight error in the momentum slab

## Overview

For the radial input the outgoing reference and the measured state
transform in the same way under orthogonal maps. Their squared difference
therefore has the same integral on all 50,000 disjoint copies of the slab
containing the two inputs. The error in the preparation need not have
this symmetry. It enters separately through the triangle inequality
in L² restricted to the slab.

## Key results

* `shell_error_invariant` gives invariance of the complex error for the
  radial input.
* `shearSlab_shell_le` bounds the squared error inside the slab by one
  fifty-thousandth of the full squared error.
* `local_settling` adds a preparation error without any symmetry assumption
  on the perturbation.

## Hypotheses

The unit hard sphere and kinetic coefficient one. The reference state is
the outgoing radial shell with the free phase restored. The local bound
is conditional on a global estimate for the flight of that shell.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set

/-- For each fixed orthogonal transformation the radial input gives the
same finite-flight discrepancy outside a set of momenta of measure zero. -/
theorem shell_error_invariant (t : ℝ) (T : Space3 ≃ₗᵢ[ℝ] Space3) :
    ∀ᵐ k : Space3, sphereMeasurement t shellInput (T k) - shellReference t (T k) =
      sphereMeasurement t shellInput k - shellReference t k := by
  filter_upwards [sphereMeasurement_invariant t T] with k hk
  simp only [hk, shellReference, shellBeam_out_phase, shellBeam, T.norm_map]

private lemma norm_difference {μ : Measure Space3} {x y : Space3 → ℂ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    ‖hx.toLp x - hy.toLp y‖ ^ 2 = ∫ k, ‖x k - y k‖ ^ 2 ∂μ := by
  rw [← MemLp.toLp_sub, norm_toLp_sq_measure]
  rfl

/-- The unperturbed radial shell pays at most one fifty-thousandth of its
global squared discrepancy on the slab, at every flight time. -/
theorem shearSlab_shell_le (t : ℝ) :
    (∫ k in shearSlab, ‖sphereMeasurement t shellInput k - shellReference t k‖ ^ 2) ≤
      shellDistance t ^ 2 / 50000 := by
  obtain ⟨U, hU⟩ := shearSlab_disjoint
  let F := fun k => ‖sphereMeasurement t shellInput k - shellReference t k‖ ^ 2
  have hx := Lp.memLp (sphereMeasurement t shellInput)
  have hy := shellReference_memLp t
  have hi : Integrable F := (hx.sub hy).integrable_norm_pow two_ne_zero
  have he (T : Space3 ≃ₗᵢ[ℝ] Space3) : ∀ᵐ k : Space3, F (T k) = F k := by
    filter_upwards [shell_error_invariant t T] with k hk
    simp only [F, hk]
  have h := integral_disjoint_copies hi (fun _ => sq_nonneg _) he
    measurableSet_shearSlab U (fun _ _ _ _ hij => hU hij)
  have hd : shellDistance t ^ 2 = ∫ k, F k := by
    simpa only [Lp.toLp_coeFn, shellReference_distance, F] using norm_difference hx hy
  rw [Fintype.card_fin, Nat.cast_ofNat, ← hd] at h
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 50000)).mpr (by rw [mul_comm]; exact h)

-- Only the nominal shell error is reduced by the geometric factor.
private lemma restricted_norm_le (W : Set Space3) (x y : SquareIntegrable) :
    ‖((Lp.memLp x).restrict W).toLp x - ((Lp.memLp y).restrict W).toLp y‖ ≤ ‖x - y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_difference]
  have hi : Integrable (fun k => ‖x k - y k‖ ^ 2) :=
    ((Lp.memLp x).sub (Lp.memLp y)).integrable_norm_pow two_ne_zero
  refine (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)).trans_eq ?_
  rw [← norm_difference (Lp.memLp x) (Lp.memLp y), Lp.toLp_coeFn, Lp.toLp_coeFn]

/-- A global bound 50000 r² for the radial shell gives a local L²
allowance r. The entire preparation error is then added in norm. -/
theorem local_settling {t r : ℝ} (hr : 0 ≤ r) (hs : shellDistance t ^ 2 ≤ 50000 * r ^ 2)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    (∫ k in shearSlab, ‖sphereMeasurement t g k - shellReference t k‖ ^ 2) ≤
      (r + 1 / 1000000000) ^ 2 := by
  let S := hardSphere 1 (by norm_num)
  let x := sphereMeasurement t g
  let y := sphereMeasurement t shellInput
  let z := shellReference t
  have hx := (Lp.memLp x).restrict shearSlab
  have hy := (Lp.memLp y).restrict shearSlab
  have hz := (shellReference_memLp t).restrict shearSlab
  have hd : ‖x - y‖ = ‖g - shellInput‖ :=
    LongTail.norm_measuredFlight_sub S.core_lt_ofShortRange S.tail_ofShortRange
      (by norm_num : (0 : ℝ) < 1) t g shellInput
  have h₁ : ‖hx.toLp x - hy.toLp y‖ ≤ 1 / 1000000000 :=
    (restricted_norm_le shearSlab x y).trans (hd.le.trans hg)
  have h₂ : ‖hy.toLp y - hz.toLp z‖ ≤ r := by
    apply le_of_sq_le_sq _ hr
    rw [norm_difference]
    exact (shearSlab_shell_le t).trans (by linarith only [hs])
  rw [← norm_difference hx hz]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (hy.toLp y) _).trans
    ((add_le_add h₁ h₂).trans_eq (add_comm _ _))

end PhyslibColdAtoms.Scattering
