/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.BraggSplitter

/-!
# Measurability of a Bragg output across a momentum window

## Overview

The finite ladder has a matrix exponential which depends continuously on
the diagonal frequencies. At each momentum the finite evolutions converge
in norm to the infinite ladder evolution. Passing to one coordinate gives
a measurable amplitude that can be integrated over a momentum window.

## Key results

* `measurable_rung` gives measurability at any fixed nonnegative time
  from a common finitely supported initial state.
* `measurable_port` applies this to the second output of a splitting pulse
  from either input mode.

## Hypotheses

Every diagonal frequency is measurable in the momentum label. The strength
and phase of the drive are constant. Each labelled state is a strong solution
of the full ladder equation.
-/

namespace PhyslibColdAtoms.Scattering

open Filter MeasureTheory PhyslibQuantumMechanics.Bragg PhyslibQuantumMechanics.Dynamics
open scoped Topology

private lemma continuous_cutoffHamiltonian (l u : ℤ) (Ω φ : ℝ) :
    Continuous (fun ω : ℤ → ℝ => cutoffHamiltonian (l := l) (u := u) ω Ω φ) := by
  refine continuous_clm_apply.mpr fun a => continuous_pi fun i => ?_
  change Continuous (fun ω : ℤ → ℝ => (ω i.val : ℂ) * a i +
    ((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed a (i.val - 1) +
    ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * cutoffEmbed a (i.val + 1))
  fun_prop

private lemma continuous_cutoff_rung {l u : ℤ} (Ω φ t : ℝ) (a : CutoffState l u) (n : ℤ) :
    Continuous (fun ω : ℤ → ℝ => cutoffEmbed (evol 1 (cutoffHamiltonian ω Ω φ) t a) n) := by
  let : NormedAlgebra ℚ (CutoffState l u →L[ℂ] CutoffState l u) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hg := continuous_cutoffHamiltonian l u Ω φ
  have he : Continuous (fun ω : ℤ → ℝ => evol 1 (cutoffHamiltonian (l := l) (u := u) ω Ω φ) t) := by
    unfold evol gen
    exact NormedSpace.exp_continuous.comp ((hg.const_smul (-(Complex.I / ((1 : ℝ) : ℂ)))).const_smul (t : ℂ))
  exact (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous.comp
    (cutoffEmbed.continuous.comp (he.clm_apply continuous_const))

variable {X : Type*} [MeasurableSpace X] {ω : X → ℤ → ℝ} {Ω φ : ℝ} {ψ : X → ℝ → Ladder}

/-- A fixed rung is measurable in the parameter of the diagonal frequencies.
The initial state only has to vanish outside a common finite interval. -/
theorem measurable_rung (hω : ∀ n, Measurable (fun k => ω k n))
    (hψ : ∀ k, IsLadderSolution (ω k) Ω φ (ψ k)) {v : Ladder} (hi : ∀ k, ψ k 0 = v)
    {l u : ℤ} (hl : l < u) (hs : ∀ i ∉ Set.Icc l u, v i = 0) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    Measurable (fun k => ψ k t n) := by
  let a (d : ℕ) : CutoffState (l - d) (u + d) := fun i => v i.val
  let b (k : X) (d : ℕ) (s : ℝ) := evol 1 (cutoffHamiltonian (ω k) Ω φ) s (a d)
  refine measurable_of_tendsto_metrizable (f := fun d k => cutoffEmbed (b k d t) n)
    (fun d => (continuous_cutoff_rung Ω φ t (a d) n).measurable.comp (measurable_pi_iff.mpr hω))
    (tendsto_pi_nhds.mpr fun k => ?_)
  have hb (d : ℕ) : IsCutoffSolution (ω k) Ω φ (b k d) :=
    isCutoffSolution_evol (ω k) Ω φ (a d)
  have h₀ (d : ℕ) : ψ k 0 = cutoffEmbed (b k d 0) := by
    rw [hi]
    ext i
    simp only [b, evol_zero, one_apply_eq_self, cutoffEmbed_apply]
    split
    · rfl
    · apply hs
      simp only [Set.mem_Icc] at *
      omega
  have htend := tendsto_cutoff hl (hψ k) (by rw [hi]; exact hs) hb h₀ ht
  exact ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous.tendsto _).comp htend

/-- A splitting pulse from either input gives a measurable amplitude in port one. -/
theorem measurable_port (hω : ∀ n, Measurable (fun k => ω k n))
    (hψ : ∀ k, IsLadderSolution (ω k) Ω φ (ψ k)) (j : Fin 2)
    (hi : ∀ k, ψ k 0 = embed (Pi.single j 1)) :
    Measurable (fun k => ψ k (25 * Real.pi) 1) := by
  refine measurable_rung hω hψ hi (show (0 : ℤ) < 1 by norm_num) ?_ (by positivity) 1
  intro i hi'
  simp only [Set.mem_Icc] at hi'
  simp [embed_apply, show i ≠ 0 by omega, show i ≠ 1 by omega]

end PhyslibColdAtoms.Scattering
