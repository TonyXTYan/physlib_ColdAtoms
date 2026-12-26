/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Function.L2Space
import PhyslibColdAtoms.Correlations.TrappedGas
import PhyslibQuantumMechanics.ManyParticles.PairedState

/-!
# The back-to-back and collinear peaks of a collision halo

## Overview

Two condensates collide and scatter pairs of atoms onto a halo. Let `q` be the momentum of an atom near
`k₀` and `q'` that of an atom near `-k₀`, each measured from its centre. For a weak source the pair has a
wave function `ψ(q, q')`, here a Gaussian with `|ψ|² ∝ exp(-∑ (qᵢ + q'ᵢ)²/2σ_b² - (qᵢ - q'ᵢ)²/2σ_r²)`:
`σ_b` is the spread of the total momentum and `σ_r > σ_b` that of the relative momentum. Mehler's formula
gives its Schmidt modes, which are Hermite functions, and in these modes the scattered atoms are in a
paired state at any gain `g < 1`. Wick's theorem then gives both peaks of `g⁽²⁾`.

* **Back to back**, one atom on each side: `g⁽²⁾(q, q') = 1 + |M(q, q')|²/(ρ(q)ρ(q'))`, and for a weak
  source `|M|²/g² → |ψ|²`. At fixed `q - q'`, this numerator has width `σ_b` in `q + q'`.
  The two marginal densities also vary with momentum, so the normalised correlation can have
  a different width.
* **Collinear**, both atoms on one side: `g⁽²⁾(q, q') = 1 + |g⁽¹⁾(q, q')|²`, which is `2` at `q = q'` as
  in a thermal gas, and for a weak source `|g⁽¹⁾|² = exp(-∑ (qᵢ - q'ᵢ)²/2w²)` with
  `w² = 2σ_b² (1 + σ_b²/σ_r²)/(1 - σ_b²/σ_r²)²`: hence `w ≥ √2 σ_b`. The ratio of `w` to
  the width of the anomalous numerator tends to `√2` as `σ_b/σ_r → 0`.

At the partner's place, `q' = -q`, `|M|² > ρρ'` at every gain, so the pair counts break the bound
`⟨I_A I_B⟩² ≤ ⟨I_A²⟩⟨I_B²⟩` that holds for classical intensities.

## Key results

* `pairWave_eq` : the sum over the Schmidt modes is the Gaussian `ψ`.
* `exists_halo` : the state exists, with infinitely many modes.
* `tendsto_g2_backToBack`, `tendsto_g2_collinear` : both peaks at any gain `0 < g < 1`, as all modes are
  included in the fields.
* `tendsto_backToBack_weak`, `tendsto_collinear_weak` : the shapes for a weak source.
* `two_mul_sq_le_collinearWidth_sq`, `tendsto_collinearWidth_sq` : the collinear peak is wider.
* `dens_mul_dens_lt_partner`, `halo_breaks_classical_bound` against `classical_bound`.

## Hypotheses

The pair wave function is a Gaussian in each direction, with `0 < σ_b < σ_r`. The condensates are not
used up and there are no collisions after the pairs are made, so the state is a paired state. The gain
`g` is the largest `tanh` of the squeezing parameters. The detector has perfect resolution and `g⁽²⁾` is
the limit in which all modes are included in the field.
-/

namespace PhyslibColdAtoms.Correlations

open Filter Topology Finset
open PhyslibQuantumMechanics.Oscillator PhyslibQuantumMechanics.ManyParticles
open scoped ComplexConjugate

/-! ## A. The bound for classical intensities -/

/-- **Classical intensities**: `⟨I_A I_B⟩² ≤ ⟨I_A²⟩⟨I_B²⟩` for any two random intensities. -/
theorem classical_bound {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {A B : Ω → ℝ}
    (hA : MeasureTheory.MemLp A 2 μ) (hB : MeasureTheory.MemLp B 2 μ) :
    (∫ ω, A ω * B ω ∂μ) ^ 2 ≤ (∫ ω, A ω ^ 2 ∂μ) * ∫ ω, B ω ^ 2 ∂μ := by
  have h1 := hA.integrable_sq
  have h2 := hB.integrable_sq
  have h3 : MeasureTheory.Integrable (fun ω => A ω * B ω) μ := hA.integrable_mul hB
  have h : ∀ s : ℝ, 0 ≤ (∫ ω, A ω ^ 2 ∂μ) * (s * s) + (2 * ∫ ω, A ω * B ω ∂μ) * s +
      ∫ ω, B ω ^ 2 ∂μ := fun s => by
    have e : ∫ ω, (s * A ω + B ω) ^ 2 ∂μ = (∫ ω, A ω ^ 2 ∂μ) * (s * s) +
        (2 * ∫ ω, A ω * B ω ∂μ) * s + ∫ ω, B ω ^ 2 ∂μ := by
      have e1 : (fun ω => (s * A ω + B ω) ^ 2) = fun ω =>
          (s * s * A ω ^ 2 + 2 * s * (A ω * B ω)) + B ω ^ 2 := by funext ω; ring
      have i1 : MeasureTheory.Integrable (fun ω => s * s * A ω ^ 2) μ := h1.const_mul _
      have i2 : MeasureTheory.Integrable (fun ω => 2 * s * (A ω * B ω)) μ := h3.const_mul _
      have i3 : MeasureTheory.Integrable (fun ω => s * s * A ω ^ 2 + 2 * s * (A ω * B ω)) μ := i1.add i2
      rw [e1, MeasureTheory.integral_add i3 h2, MeasureTheory.integral_add i1 i2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      ring
    rw [← e]
    exact MeasureTheory.integral_nonneg fun ω => sq_nonneg _
  have h4 := discrim_le_zero h
  rw [discrim] at h4
  linarith

/-! ## B. The pair wave function and its Schmidt modes -/

variable {d : ℕ}

/-- The widths of the halo's pair wave function: `σ_b` for the total momentum of a pair and `σ_r` for
the relative momentum, along each direction. -/
structure PairWidths (d : ℕ) where
  /-- spread of the total momentum -/
  σb : Fin d → ℝ
  /-- spread of the relative momentum -/
  σr : Fin d → ℝ
  pos : ∀ i, 0 < σb i
  lt : ∀ i, σb i < σr i

namespace PairWidths

variable (H : PairWidths d) (g : ℝ)

/-- The length `√(σ_b σ_r)` of the Schmidt modes. -/
noncomputable def size (i : Fin d) : ℝ := √(H.σb i * H.σr i)

/-- The ratio `(σ_r - σ_b)/(σ_r + σ_b)` of one Schmidt coefficient to the one before. -/
noncomputable def ratio (i : Fin d) : ℝ := (H.σr i - H.σb i) / (H.σr i + H.σb i)

lemma σr_pos (i : Fin d) : 0 < H.σr i := (H.pos i).trans (H.lt i)

lemma size_pos (i : Fin d) : 0 < H.size i := Real.sqrt_pos.2 (mul_pos (H.pos i) (H.σr_pos i))

lemma size_sq (i : Fin d) : H.size i ^ 2 = H.σb i * H.σr i :=
  Real.sq_sqrt (mul_pos (H.pos i) (H.σr_pos i)).le

lemma ratio_pos (i : Fin d) : 0 < H.ratio i :=
  div_pos (sub_pos.2 (H.lt i)) (add_pos (H.σr_pos i) (H.pos i))

lemma ratio_lt_one (i : Fin d) : H.ratio i < 1 := by
  rw [ratio, div_lt_one (add_pos (H.σr_pos i) (H.pos i))]; linarith [H.pos i]

lemma abs_ratio_lt_one (i : Fin d) : |H.ratio i| < 1 := by
  rw [abs_of_pos (H.ratio_pos i)]; exact H.ratio_lt_one i

/-- The pair wave function `ψ(q, q')`, up to its norm. -/
noncomputable def pairWave (q q' : Fin d → ℝ) : ℝ := mehlerD H.size H.ratio q (-q')

/-- **The pair wave function is the Gaussian** `ψ = ψ₀ exp(-∑ (q + q')²/4σ_b² - (q - q')²/4σ_r²)`. -/
theorem pairWave_eq (q q' : Fin d → ℝ) : H.pairWave q q' = H.pairWave 0 0 *
    Real.exp (-∑ i, ((q i + q' i) ^ 2 / (4 * H.σb i ^ 2) + (q i - q' i) ^ 2 / (4 * H.σr i ^ 2))) := by
  rw [pairWave, pairWave, mehlerD, mehlerD, ← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hb := H.pos i
  have hr := H.σr_pos i
  have h1 : (1 - H.ratio i) / (1 + H.ratio i) = H.σb i / H.σr i := by
    have h3 := (add_pos hr hb).ne'
    have h4 : 1 - H.ratio i = 2 * H.σb i / (H.σr i + H.σb i) := by rw [ratio]; field_simp; ring
    have h5 : 1 + H.ratio i = 2 * H.σr i / (H.σr i + H.σb i) := by rw [ratio]; field_simp; ring
    rw [h4, h5, div_div_div_cancel_right₀ h3, mul_div_mul_left _ _ two_ne_zero]
  have h2 : (1 + H.ratio i) / (1 - H.ratio i) = H.σr i / H.σb i := by
    rw [← inv_div, h1, inv_div]
  rw [mehler, mehler, h1, h2, H.size_sq, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Pi.neg_apply, Pi.zero_apply]
  field_simp
  ring

/-- The Schmidt modes near `k₀`. -/
noncomputable def modeA (j : Fin d → ℕ) (q : Fin d → ℝ) : ℂ := ((waveD H.size j q : ℝ) : ℂ)

/-- The Schmidt modes near `-k₀`: the mirror images. -/
noncomputable def modeB (j : Fin d → ℕ) (q : Fin d → ℝ) : ℂ := ((waveD H.size j (-q) : ℝ) : ℂ)

/-- The amplitude `t_j = g ∏ rᵢ^{jᵢ}` of the pair of modes `j`, `tanh` of its squeezing parameter. -/
noncomputable def schmidt (j : Fin d → ℕ) : ℂ := ((g * boltzD H.ratio j : ℝ) : ℂ)

/-- The pair wave function is the sum over its Schmidt modes. -/
theorem hasSum_schmidt (q q' : Fin d → ℝ) :
    HasSum (fun j => H.schmidt g j * (H.modeA j q * H.modeB j q')) ((g * H.pairWave q q' : ℝ) : ℂ) := by
  rw [pairWave]
  convert Complex.hasSum_ofReal.2
    ((hasSum_waveD H.size_pos H.abs_ratio_lt_one q (-q')).mul_left g) using 1
  funext j
  rw [schmidt, modeA, modeB]; push_cast; ring

/-- The pair amplitude `M(q, q')` at the gain `g`. -/
noncomputable def amplitude (q q' : Fin d → ℝ) : ℝ :=
  ∑' l : ℕ, g ^ (2 * l + 1) * mehlerD H.size (fun i => H.ratio i ^ (2 * l + 1)) q (-q')

/-- `G⁽¹⁾(q, q')` of one side at the gain `g`; the density is `corr q q`. -/
noncomputable def corr (q q' : Fin d → ℝ) : ℝ :=
  ∑' l : ℕ, g ^ (2 * l + 2) * mehlerD H.size (fun i => H.ratio i ^ (2 * l + 2)) q q'

lemma corr_neg (q q' : Fin d → ℝ) : H.corr g (-q) (-q') = H.corr g q q' := by
  have h : ∀ τ : Fin d → ℝ, mehlerD H.size τ (-q) (-q') = mehlerD H.size τ q q' := fun τ =>
    prod_congr rfl fun i _ => by
      rw [mehler, mehler, Pi.neg_apply, Pi.neg_apply,
        show (-q i + -q' i) ^ 2 = (q i + q' i) ^ 2 by ring,
        show (-q i - -q' i) ^ 2 = (q i - q' i) ^ 2 by ring]
  simp only [corr, h]

variable {g}

lemma summable_gain (h0 : 0 < g) (h1 : g < 1) (b : ℕ) : Summable fun l : ℕ => |g| ^ (2 * l + b) := by
  rw [abs_of_pos h0]
  have h := (summable_geometric_of_lt_one (sq_nonneg g) (pow_lt_one₀ h0.le h1 two_ne_zero)).mul_right
    (g ^ b)
  refine h.congr fun l => ?_
  rw [pow_add, pow_mul]

lemma schmidt_pos (h0 : 0 < g) (j : Fin d → ℕ) : 0 < g * boltzD H.ratio j :=
  mul_pos h0 (prod_pos fun i _ => pow_pos (H.ratio_pos i) _)

lemma schmidt_lt_one (h0 : 0 < g) (h1 : g < 1) (j : Fin d → ℕ) : g * boltzD H.ratio j < 1 :=
  (mul_le_of_le_one_right h0.le (boltzD_le_one (fun i => (H.ratio_pos i).le) H.ratio_lt_one j)).trans_lt
    h1

lemma norm_schmidt (h0 : 0 < g) (j : Fin d → ℕ) : ‖H.schmidt g j‖ = g * boltzD H.ratio j := by
  rw [schmidt, Complex.norm_real, Real.norm_of_nonneg (H.schmidt_pos h0 j).le]

private lemma geom_sum {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (b : ℕ) :
    ∑' l : ℕ, s ^ (2 * l + b) = s ^ b / (1 - s ^ 2) := by
  simp_rw [pow_add, pow_mul]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (sq_nonneg s) (pow_lt_one₀ h0.le h1 two_ne_zero)]
  ring

lemma pairOcc_eq (h0 : 0 < g) (j : Fin d → ℕ) : IsPaired.pairOcc 1 (H.schmidt g) j =
    (g * boltzD H.ratio j) ^ 2 / (1 - (g * boltzD H.ratio j) ^ 2) := by
  rw [IsPaired.pairOcc, H.norm_schmidt h0, one_mul]

lemma pairMean_eq (h0 : 0 < g) (j : Fin d → ℕ) : IsPaired.pairMean 1 (H.schmidt g) j =
    ((g * boltzD H.ratio j / (1 - (g * boltzD H.ratio j) ^ 2) : ℝ) : ℂ) := by
  rw [IsPaired.pairMean, H.norm_schmidt h0, one_mul, schmidt, Complex.ofReal_div]

/-- **The pair amplitude at any gain** is the sum over the Schmidt modes. -/
theorem hasSum_amplitude (h0 : 0 < g) (h1 : g < 1) (q q' : Fin d → ℝ) :
    HasSum (fun j => IsPaired.pairMean 1 (H.schmidt g) j * (H.modeA j q * H.modeB j q'))
      ((H.amplitude g q q' : ℝ) : ℂ) := by
  have h := hasSum_clusters (z := g) (e := fun l => 2 * l + 1) H.size_pos (fun i => (H.ratio_pos i).le)
    H.ratio_lt_one (fun l => by omega) (summable_gain h0 h1 1) q (-q')
  rw [amplitude]
  convert Complex.hasSum_ofReal.2 h using 1
  funext j
  rw [H.pairMean_eq h0, modeA, modeB, geom_sum (H.schmidt_pos h0 j) (H.schmidt_lt_one h0 h1 j) 1,
    pow_one]
  push_cast; ring

private lemma hasSum_corr_real (h0 : 0 < g) (h1 : g < 1) (q q' : Fin d → ℝ) :
    HasSum (fun j => IsPaired.pairOcc 1 (H.schmidt g) j * (waveD H.size j q * waveD H.size j q'))
      (H.corr g q q') := by
  have h := hasSum_clusters (z := g) (e := fun l => 2 * l + 2) H.size_pos (fun i => (H.ratio_pos i).le)
    H.ratio_lt_one (fun l => by omega) (summable_gain h0 h1 2) q q'
  rw [corr]
  convert h using 1
  funext j
  rw [H.pairOcc_eq h0, geom_sum (H.schmidt_pos h0 j) (H.schmidt_lt_one h0 h1 j) 2]

/-- **`G⁽¹⁾` of one side at any gain.** -/
theorem hasSum_corr (h0 : 0 < g) (h1 : g < 1) (q q' : Fin d → ℝ) :
    HasSum (fun j => ((IsPaired.pairOcc 1 (H.schmidt g) j : ℝ) : ℂ) *
      (conj (H.modeA j q) * H.modeA j q')) (1 * ((H.corr g q q' : ℝ) : ℂ)) := by
  rw [one_mul]
  convert Complex.hasSum_ofReal.2 (H.hasSum_corr_real h0 h1 q q') using 1
  funext j
  rw [modeA, modeA, Complex.conj_ofReal]; push_cast; ring

theorem hasSum_densA (h0 : 0 < g) (h1 : g < 1) (q : Fin d → ℝ) :
    HasSum (fun j => IsPaired.pairOcc 1 (H.schmidt g) j * ‖H.modeA j q‖ ^ 2) (H.corr g q q) := by
  convert H.hasSum_corr_real h0 h1 q q using 1
  funext j
  rw [modeA, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]

theorem hasSum_densB (h0 : 0 < g) (h1 : g < 1) (q : Fin d → ℝ) :
    HasSum (fun j => IsPaired.pairOcc 1 (H.schmidt g) j * ‖H.modeB j q‖ ^ 2) (H.corr g q q) := by
  rw [← H.corr_neg]
  exact H.hasSum_densA h0 h1 (-q)

lemma pairOcc_nonneg (h0 : 0 < g) (h1 : g < 1) (j : Fin d → ℕ) :
    0 ≤ IsPaired.pairOcc 1 (H.schmidt g) j := by
  rw [H.pairOcc_eq h0]
  exact div_nonneg (sq_nonneg _) (sub_nonneg.2 (pow_le_one₀ (H.schmidt_pos h0 j).le
    (H.schmidt_lt_one h0 h1 j).le))

/-- The density is positive everywhere. -/
theorem corr_pos (h0 : 0 < g) (h1 : g < 1) (q : Fin d → ℝ) : 0 < H.corr g q q := by
  have h := H.hasSum_corr_real h0 h1 q q
  rw [← h.tsum_eq]
  refine h.summable.tsum_pos (fun j => mul_nonneg (H.pairOcc_nonneg h0 h1 j) (mul_self_nonneg _)) 0
    (mul_pos ?_ (mul_self_pos.2 (waveD_zero_ne H.size_pos q)))
  rw [H.pairOcc_eq h0]
  have h2 := H.schmidt_pos h0 0
  exact div_pos (pow_pos h2 2) (sub_pos.2 (pow_lt_one₀ h2.le (H.schmidt_lt_one h0 h1 0) two_ne_zero))

/-! ## C. The two peaks at any gain -/

/-- **The state of the halo exists**: a normalised vector of the boson Fock space with infinitely many
pairs of modes, in which the pairs have the wave function `gψ`. -/
theorem exists_halo (h0 : 0 < g) (h1 : g < 1) :
    ∃ Ω : SmoothFock ((Fin d → ℕ) ⊕ (Fin d → ℕ)), ‖Ω‖ = 1 ∧
      IsPaired 1 (fun k => SmoothFock.modes.ann (Sum.inl k)) (fun k => SmoothFock.modes.cre (Sum.inl k))
        (fun k => SmoothFock.modes.ann (Sum.inr k)) (fun k => SmoothFock.modes.cre (Sum.inr k))
        (H.schmidt g) (vectorMean Ω) := by
  have ht : ∀ j, ‖H.schmidt g j‖ < 1 := fun j => by
    rw [H.norm_schmidt h0]; exact H.schmidt_lt_one h0 h1 j
  have hs : Summable fun j => ‖H.schmidt g j‖ ^ 2 := by
    have h : Summable fun j => boltzD H.ratio j := by
      have h2 := (hasSum_prod_axes fun i => hasSum_geometric_of_lt_one (H.ratio_pos i).le
        (H.ratio_lt_one i)).summable
      exact h2
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) (h.mul_left g)
    rw [H.norm_schmidt h0, pow_two]
    exact mul_le_of_le_one_left (H.schmidt_pos h0 j).le (H.schmidt_lt_one h0 h1 j).le
  obtain ⟨Ω, h2, h3, h4⟩ := SmoothFock.exists_paired ht hs
  exact ⟨Ω, h2, isPaired_bose _ h2 h3 h4 ht⟩

section peaks

variable {A : Type*} [Ring A] [Algebra ℂ A] {a ad b bd : (Fin d → ℕ) → A} {ω : A →ₗ[ℂ] ℂ}

/-- **The back-to-back peak** at any gain: `g⁽²⁾ = 1 + M(q, q')²/(ρ(q)ρ(q'))` between the two sides. -/
theorem tendsto_g2_backToBack (h0 : 0 < g) (h1 : g < 1)
    (hp : IsPaired 1 a ad b bd (H.schmidt g) ω) (q q' : Fin d → ℝ) :
    Tendsto (fun S => g2 ω (fieldDag S H.modeA ad) (field S H.modeA a) (fieldDag S H.modeB bd)
      (field S H.modeB b) q q') atTop
      (𝓝 ((1 + H.amplitude g q q' ^ 2 / (H.corr g q q * H.corr g q' q') : ℝ) : ℂ)) := by
  have hp' : IsPaired ((1 : ℝ) : ℂ) a ad b bd (H.schmidt g) ω := by simpa using hp
  have ha := H.hasSum_densA h0 h1 q
  have hb := H.hasSum_densB h0 h1 q'
  have hm := H.hasSum_amplitude h0 h1 q q'
  have h := hp'.tendsto_g2_cross ha.summable hb.summable hm.summable
    (by rw [modeDensInf, ha.tsum_eq]; exact H.corr_pos h0 h1 q)
    (by rw [modeDensInf, hb.tsum_eq]; exact H.corr_pos h0 h1 q')
  rwa [hm.tsum_eq, modeDensInf, ha.tsum_eq, modeDensInf, hb.tsum_eq, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h

/-- `|g⁽¹⁾(q, q')|²` on one side. -/
noncomputable def collinear (g : ℝ) (q q' : Fin d → ℝ) : ℝ :=
  H.corr g q q' ^ 2 / (H.corr g q q * H.corr g q' q')

/-- **The collinear peak** at any gain: `g⁽²⁾ = 1 + |g⁽¹⁾|²` on one side, as in a thermal gas. -/
theorem tendsto_g2_collinear (h0 : 0 < g) (h1 : g < 1)
    (hp : IsPaired 1 a ad b bd (H.schmidt g) ω) (q q' : Fin d → ℝ) :
    Tendsto (fun S => g2 ω (fieldDag S H.modeA ad) (field S H.modeA a) (fieldDag S H.modeA ad)
      (field S H.modeA a) q q') atTop (𝓝 ((1 + H.collinear g q q' : ℝ) : ℂ)) := by
  have hp' : IsPaired ((1 : ℝ) : ℂ) a ad b bd (H.schmidt g) ω := by simpa using hp
  have ha := H.hasSum_densA h0 h1 q
  have hb := H.hasSum_densA h0 h1 q'
  have h := hp'.tendsto_g2_sameA (H.pairOcc_nonneg h0 h1) ha.summable hb.summable
    (by rw [modeDensInf, ha.tsum_eq]; exact H.corr_pos h0 h1 q)
    (by rw [modeDensInf, hb.tsum_eq]; exact H.corr_pos h0 h1 q')
  rwa [norm_sq_modeG1Inf (by simp) (H.hasSum_corr h0 h1 q q') ha hb (H.corr_pos h0 h1 q)
    (H.corr_pos h0 h1 q'), one_mul] at h

end peaks

/-- The collinear peak has the height `g⁽²⁾ = 2` at any gain. -/
theorem collinear_self (h0 : 0 < g) (h1 : g < 1) (q : Fin d → ℝ) : H.collinear g q q = 1 := by
  have h := H.corr_pos h0 h1 q
  rw [collinear, pow_two, div_self (mul_pos h h).ne']

/-- **At the partner's place `|M|² > ρρ'`**, at every gain: `g⁽²⁾(q, -q) > 2`. -/
theorem dens_mul_dens_lt_partner (h0 : 0 < g) (h1 : g < 1) (q : Fin d → ℝ) :
    H.corr g q q * H.corr g (-q) (-q) < H.amplitude g q (-q) ^ 2 := by
  have h2 : HasSum (fun j => g * boltzD H.ratio j / (1 - (g * boltzD H.ratio j) ^ 2) *
      (waveD H.size j q * waveD H.size j q)) (H.amplitude g q (-q)) := by
    have h := H.hasSum_amplitude h0 h1 q (-q)
    refine Complex.hasSum_ofReal.1 ?_
    convert h using 1
    funext j
    rw [H.pairMean_eq h0, modeA, modeB, neg_neg]; push_cast; ring
  have h3 := H.hasSum_corr_real h0 h1 q q
  have h4 : ∀ j, IsPaired.pairOcc 1 (H.schmidt g) j < g * boltzD H.ratio j /
      (1 - (g * boltzD H.ratio j) ^ 2) := fun j => by
    have h5 := H.schmidt_pos h0 j
    have h6 := H.schmidt_lt_one h0 h1 j
    rw [H.pairOcc_eq h0]
    refine div_lt_div_of_pos_right ?_ (sub_pos.2 (pow_lt_one₀ h5.le h6 two_ne_zero))
    nlinarith
  have h7 : H.corr g q q < H.amplitude g q (-q) := by
    rw [← h2.tsum_eq, ← h3.tsum_eq]
    exact h3.summable.tsum_lt_tsum (i := 0)
      (fun j => mul_le_mul_of_nonneg_right (h4 j).le (mul_self_nonneg _))
      (mul_lt_mul_of_pos_right (h4 0) (mul_self_pos.2 (waveD_zero_ne H.size_pos q))) h2.summable
  rw [H.corr_neg, ← pow_two]
  exact pow_lt_pow_left₀ h7 (H.corr_pos h0 h1 q).le two_ne_zero

/-- **The halo breaks the bound for classical intensities** at every gain: with the pair densities
`G_AB = ρρ' + M²` between the sides and `2ρ²`, `2ρ'²` on each side, `G_AB² > G_AA G_BB` at `q' = -q`. -/
theorem halo_breaks_classical_bound (h0 : 0 < g) (h1 : g < 1) (q : Fin d → ℝ) :
    2 * H.corr g q q ^ 2 * (2 * H.corr g (-q) (-q) ^ 2) <
      (H.corr g q q * H.corr g (-q) (-q) + H.amplitude g q (-q) ^ 2) ^ 2 :=
  (cauchySchwarz_violated_iff (H.corr_pos h0 h1 q).le (H.corr_pos h0 h1 (-q)).le (sq_nonneg _)).2
    (H.dens_mul_dens_lt_partner h0 h1 q)

/-! ## D. The shapes of the peaks for a weak source -/

/-- For a weak source the pair amplitude is `gψ`. -/
theorem tendsto_amplitude (q q' : Fin d → ℝ) :
    Tendsto (fun g => H.amplitude g q q' / g) (𝓝[>] 0) (𝓝 (H.pairWave q q')) := by
  have h := (tendsto_clusters H.size_pos (fun i => (H.ratio_pos i).le) H.ratio_lt_one one_le_two le_rfl
    q (-q')).mono_left (nhdsWithin_mono 0 fun _ hx => (Set.mem_Ioi.1 hx).ne')
  simpa only [pow_one, amplitude, pairWave] using h

/-- **The anomalous numerator of a weak source**: `|M|²/g²` tends to the Gaussian with the width `σ_b` in
`q + q'` and `σ_r` in `q - q'`. -/
theorem tendsto_backToBack_weak (q q' : Fin d → ℝ) :
    Tendsto (fun g => H.amplitude g q q' ^ 2 / g ^ 2) (𝓝[>] 0) (𝓝 (H.pairWave 0 0 ^ 2 *
      Real.exp (-∑ i, ((q i + q' i) ^ 2 / (2 * H.σb i ^ 2) + (q i - q' i) ^ 2 / (2 * H.σr i ^ 2))))) := by
  have h := (H.tendsto_amplitude q q').pow 2
  have e : ((2 : ℕ) : ℝ) * ∑ i, ((q i + q' i) ^ 2 / (4 * H.σb i ^ 2) +
      (q i - q' i) ^ 2 / (4 * H.σr i ^ 2)) = ∑ i, ((q i + q' i) ^ 2 / (2 * H.σb i ^ 2) +
        (q i - q' i) ^ 2 / (2 * H.σr i ^ 2)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hb := (H.pos i).ne'
    have hr := (H.σr_pos i).ne'
    push_cast; field_simp; ring
  rw [H.pairWave_eq, mul_pow, ← Real.exp_nat_mul, mul_neg, e] at h
  simpa only [div_pow] using h

/-- For a weak source `G⁽¹⁾ = g² K`, the marginal of `|ψ|²` on the diagonal. -/
theorem tendsto_corr (q q' : Fin d → ℝ) : Tendsto (fun g => H.corr g q q' / g ^ 2) (𝓝[>] 0)
    (𝓝 (mehlerD H.size (fun i => H.ratio i ^ 2) q q')) :=
  (tendsto_clusters H.size_pos (fun i => (H.ratio_pos i).le) H.ratio_lt_one one_le_two one_le_two
    q q').mono_left (nhdsWithin_mono 0 fun _ hx => (Set.mem_Ioi.1 hx).ne')

/-- The width `w` of the collinear peak, `w² = 2σ_b² (1 + σ_b²/σ_r²)/(1 - σ_b²/σ_r²)²`. -/
noncomputable def collinearWidth (i : Fin d) : ℝ :=
  √(2 * H.σb i ^ 2 * (1 + H.σb i ^ 2 / H.σr i ^ 2) / (1 - H.σb i ^ 2 / H.σr i ^ 2) ^ 2)

lemma collinearWidth_sq (i : Fin d) : H.collinearWidth i ^ 2 =
    2 * H.σb i ^ 2 * (1 + H.σb i ^ 2 / H.σr i ^ 2) / (1 - H.σb i ^ 2 / H.σr i ^ 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- **The collinear peak of a weak source**: `|g⁽¹⁾|² = exp(-∑ (q - q')²/2w²)`. -/
theorem tendsto_collinear_weak (q q' : Fin d → ℝ) :
    Tendsto (fun g => H.collinear g q q') (𝓝[>] 0)
      (𝓝 (Real.exp (-∑ i, (q i - q' i) ^ 2 / (2 * H.collinearWidth i ^ 2)))) := by
  have ht : ∀ i, |H.ratio i ^ 2| < 1 := fun i => abs_pow_lt_one (H.ratio_pos i).le (H.ratio_lt_one i)
    one_le_two
  have e : ∑ i, (q i - q' i) ^ 2 / (2 * H.collinearWidth i ^ 2) =
      ∑ i, 2 * H.ratio i ^ 2 / (1 - (H.ratio i ^ 2) ^ 2) * (q i - q' i) ^ 2 / H.size i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    have hb := H.pos i
    have hr := H.σr_pos i
    have hd := sub_pos.2 (H.lt i)
    have h1 : 1 - H.σb i ^ 2 / H.σr i ^ 2 =
        (H.σr i - H.σb i) * (H.σr i + H.σb i) / H.σr i ^ 2 := by field_simp; ring
    have h2 : 1 - (H.ratio i ^ 2) ^ 2 = 8 * H.σb i * H.σr i * (H.σr i ^ 2 + H.σb i ^ 2) /
        (H.σr i + H.σb i) ^ 4 := by rw [ratio]; field_simp; ring
    have h3 : 1 + H.σb i ^ 2 / H.σr i ^ 2 = (H.σr i ^ 2 + H.σb i ^ 2) / H.σr i ^ 2 := by
      field_simp
    rw [collinearWidth_sq, h1, h2, h3, H.size_sq, ratio]
    field_simp
    ring
  rw [e, ← mehlerD_sq_div H.size_pos ht]
  refine (((H.tendsto_corr q q').pow 2).div ((H.tendsto_corr q q).mul (H.tendsto_corr q' q'))
    (mul_pos (mehlerD_pos H.size_pos ht q q) (mehlerD_pos H.size_pos ht q' q')).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : g ≠ 0 := ne_of_gt hg
  simp only [Pi.div_apply]
  rw [collinear, div_pow, div_mul_div_comm, ← pow_two,
    div_div_div_cancel_right₀ (pow_ne_zero 2 (pow_ne_zero 2 hg0))]

/-- **The collinear width is at least `√2` times the width of the anomalous numerator.** -/
theorem two_mul_sq_le_collinearWidth_sq (i : Fin d) :
    2 * H.σb i ^ 2 ≤ H.collinearWidth i ^ 2 := by
  have hb := H.pos i
  have hr := H.σr_pos i
  have h1 : H.σb i ^ 2 / H.σr i ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; exact pow_lt_pow_left₀ (H.lt i) hb.le two_ne_zero
  have h2 : 0 < H.σb i ^ 2 / H.σr i ^ 2 := by positivity
  rw [collinearWidth_sq, le_div_iff₀ (pow_pos (sub_pos.2 h1) 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

/-- **By exactly `√2` when the relative momentum is spread far more than the total**: for a fixed `σ_b`,
`2σ_b² (1 + σ_b²/σ_r²)/(1 - σ_b²/σ_r²)² → 2σ_b²`. -/
theorem tendsto_collinearWidth_sq (s : ℝ) :
    Tendsto (fun r : ℝ => 2 * s ^ 2 * (1 + s ^ 2 / r ^ 2) / (1 - s ^ 2 / r ^ 2) ^ 2) atTop
      (𝓝 (2 * s ^ 2)) := by
  have h : Tendsto (fun r : ℝ => s ^ 2 / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h2 := (tendsto_const_nhds (x := 2 * s ^ 2)).mul (h.const_add 1)
  have h3 := (h.const_sub 1).pow 2
  have h4 := h2.div h3 (by norm_num)
  rw [add_zero, sub_zero, one_pow, mul_one, div_one] at h4
  exact h4

end PairWidths

end PhyslibColdAtoms.Correlations
