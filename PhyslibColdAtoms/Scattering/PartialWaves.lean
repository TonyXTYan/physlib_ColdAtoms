/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FreeWaves
import PhyslibColdAtoms.Scattering.PWave

/-!
# Every partial wave, and a bound without the height of the core

## Overview

The partial wave with angular momentum `l` has the radial function `u_l = r^{l+1}v_l(r)`, where
`v_l` is the wave of `RegularSolution` with `d = 2l + 2`. Outside the range `R` it is
`C_l ŝ_l(kr) + D_l ĉ_l(kr)`, which is `sin(kr - lπ/2 + δ_l)` far away, with `tan δ_l = D_l/C_l`.

Everything the outside knows of the potential is one number at the edge, the growth
`q_l = R u_l'(R)/u_l(R)`. A free wave has `q_l ≈ l + 1`, and a wave that dies away outside has
`q_l ≈ -l`. When `q_l ≥ 1` and `kR ≤ 1` the phase shift is small,

`|tan δ_l| ≤ (kR)^{2l+1}/((2l+1)!!(2l-1)!!)`,

**however strong the potential is inside**: neither its depth nor the height of a core occurs.

## Key results

* `ShortRange.wave_outside`, `ShortRange.phase_far` : the wave outside and far away.
* `ShortRange.im_partialAmplitude`, `ShortRange.norm_partialAmplitude_le` : `Im f_l = k|f_l|²` and
  `|f_l| ≤ |tan δ_l|/k`; `partialAmplitude_one` : for `l = 1` this is the p-wave of `PWave`.
* `ShortRange.abs_waveSin_le`, `ShortRange.norm_partialAmplitude_le_of_grows` : the bound above.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval Nat

namespace ShortRange

variable (S : ShortRange)

/-! ## A. The radial function -/

/-- The radial function `u_l = r^{l+1} v_l(r)` of the partial wave `l`. -/
noncomputable def radial (l : ℕ) (k r : ℝ) : ℝ := r ^ (l + 1) * S.regular (2 * l + 2) k r

/-- Its slope. -/
noncomputable def radialSlope (l : ℕ) (k r : ℝ) : ℝ :=
  (l + 1) * r ^ l * S.regular (2 * l + 2) k r + S.flux (2 * l + 2) k r / r ^ (l + 1)

lemma continuous_radial (l : ℕ) (k : ℝ) : Continuous (S.radial l k) :=
  (continuous_pow _).mul (S.continuous_regular _ k)

lemma continuousAt_radialSlope (l : ℕ) (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContinuousAt (S.radialSlope l k) r :=
  ((continuous_const.mul (continuous_pow l)).mul (S.continuous_regular _ k)).continuousAt.add
    ((S.continuous_flux _ k).continuousAt.div (continuous_pow _).continuousAt (pow_ne_zero _ hr))

lemma hasDerivAt_radial (l : ℕ) (k : ℝ) {r : ℝ} (hr0 : r ≠ 0) (hr : S.core ≤ r) :
    HasDerivAt (S.radial l k) (S.radialSlope l k r) r := by
  refine ((hasDerivAt_pow (l + 1) r).mul (S.hasDerivAt_regular (2 * l + 2) k hr)).congr_deriv ?_
  rw [radialSlope, show 2 * l + 2 = (l + 1) + (l + 1) by ring, pow_add r (l + 1) (l + 1),
    Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

/-- The slope changes as `u'' = (l(l+1)/r² + κ) u` where the flux changes as `(rᵈv')' = rᵈ κ v`. -/
lemma hasDerivWithinAt_radialSlope_of (l : ℕ) (k : ℝ) {r κ : ℝ} {s : Set ℝ} (hr0 : r ≠ 0)
    (hr : S.core ≤ r) (h : HasDerivWithinAt (S.flux (2 * l + 2) k)
      (r ^ (2 * l + 2) * (κ * S.regular (2 * l + 2) k r)) s r) :
    HasDerivWithinAt (S.radialSlope l k) ((l * (l + 1) / r ^ 2 + κ) * S.radial l k r) s r := by
  have h1 := (((hasDerivAt_pow l r).const_mul ((l : ℝ) + 1)).mul
    (S.hasDerivAt_regular (2 * l + 2) k hr)).hasDerivWithinAt (s := s)
  have h2 := h.div ((hasDerivAt_pow (l + 1) r).hasDerivWithinAt (s := s)) (pow_ne_zero _ hr0)
  refine (h1.add h2).congr_deriv ?_
  have e : (l : ℝ) * r ^ (l - 1) * r = l * r ^ l := by
    cases l with
    | zero => simp
    | succ l => rw [Nat.add_sub_cancel, pow_succ]; ring
  have e' : (l : ℝ) * r ^ (l - 1) = l * r ^ l / r := by rw [← e]; field_simp
  rw [radial, e', show 2 * l + 2 = (l + 1) + (l + 1) by ring, pow_add r (l + 1) (l + 1),
    Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

/-- **The radial equation** `u'' = (l(l+1)/r² + U - k²) u`, where the potential is continuous. -/
theorem hasDerivAt_radialSlope (l : ℕ) (k : ℝ) {r : ℝ} (hr0 : r ≠ 0) (hr : S.core ≤ r)
    (hc : ContinuousAt S.U r) : HasDerivAt (S.radialSlope l k)
      ((l * (l + 1) / r ^ 2 + S.coeff k r) * S.radial l k r) r :=
  hasDerivWithinAt_univ.1 (S.hasDerivWithinAt_radialSlope_of l k hr0 hr
    (S.hasDerivAt_flux _ k hc).hasDerivWithinAt)

/-- Outside the range `u'' = (l(l+1)/r² - k²) u`. -/
lemma hasDerivWithinAt_radialSlope (l : ℕ) (k : ℝ) {r : ℝ} (hr0 : 0 < r) (hr : S.range ≤ r) :
    HasDerivWithinAt (S.radialSlope l k) ((l * (l + 1) / r ^ 2 - k ^ 2) * S.radial l k r)
      (Ici r) r :=
  (S.hasDerivWithinAt_radialSlope_of l k hr0.ne' (S.core_le.trans hr)
    (S.hasDerivWithinAt_flux (2 * l + 2) k hr)).congr_deriv (by ring)

/-- The wave and its slope never vanish together. -/
theorem radial_ne_zero_or (l : ℕ) (k : ℝ) {r : ℝ} (hr0 : 0 < r) (hr : S.core ≤ r) :
    S.radial l k r ≠ 0 ∨ S.radialSlope l k r ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : S.regular (2 * l + 2) k r = 0 :=
    (mul_eq_zero.1 h.1).resolve_left (pow_ne_zero _ hr0.ne')
  have h2 : S.flux (2 * l + 2) k r = 0 := by
    have := h.2
    rw [radialSlope, h1, mul_zero, zero_add] at this
    exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ hr0.ne')
  exact (S.regular_ne_zero_or_flux_ne_zero _ k hr0 hr).elim (· h1) (· h2)

/-! ## B. Outside the range -/

/-- The combination `(u' f(kr) - u k f'(kr))/k`, which does not depend on `r` outside. -/
noncomputable def matchWith (l : ℕ) (f f' : ℝ → ℝ) (k r : ℝ) : ℝ :=
  (S.radialSlope l k r * f (k * r) - S.radial l k r * (k * f' (k * r))) / k

variable {S} in
lemma matchWith_eq {l : ℕ} {f f' : ℝ → ℝ} (h1 : ∀ x, x ≠ 0 → HasDerivAt f (f' x) x)
    (h2 : ∀ x, x ≠ 0 → HasDerivAt f' ((l * (l + 1) / x ^ 2 - 1) * f x) x) {k : ℝ} (hk : k ≠ 0)
    (hR : 0 < S.range) {r : ℝ} (hr : S.range ≤ r) :
    S.matchWith l f f' k r = S.matchWith l f f' k S.range := by
  have lin : ∀ x, HasDerivAt (fun r => k * r) k x := fun x => by
    simpa using (hasDerivAt_id x).const_mul k
  have d1 : ∀ x, x ≠ 0 → HasDerivAt (fun r => f (k * r)) (f' (k * x) * k) x := fun x hx =>
    (h1 _ (mul_ne_zero hk hx)).comp x (lin x)
  have d2 : ∀ x, x ≠ 0 → HasDerivAt (fun r => f' (k * r))
      ((l * (l + 1) / (k * x) ^ 2 - 1) * f (k * x) * k) x := fun x hx =>
    (h2 _ (mul_ne_zero hk hx)).comp x (lin x)
  have d : ∀ x, S.range ≤ x → HasDerivWithinAt (S.matchWith l f f' k) 0 (Ici x) x := fun x hx => by
    have hx0 : 0 < x := hR.trans_le hx
    refine ((((S.hasDerivWithinAt_radialSlope l k hx0 hx).mul (d1 x hx0.ne').hasDerivWithinAt).sub
      ((S.hasDerivAt_radial l k hx0.ne' (S.core_le.trans hx)).hasDerivWithinAt.mul
        ((d2 x hx0.ne').const_mul k).hasDerivWithinAt)).div_const k).congr_deriv ?_
    have := hx0.ne'
    field_simp
    ring
  refine constant_of_has_deriv_right_zero (fun x hx => ?_) (fun x hx => d x hx.1) r
    (right_mem_Icc.2 hr)
  have hx0 : x ≠ 0 := (hR.trans_le hx.1).ne'
  exact ((((S.continuousAt_radialSlope l k hx0).mul (d1 x hx0).continuousAt).sub
    ((S.continuous_radial l k).continuousAt.mul
      ((d2 x hx0).continuousAt.const_mul k))).div_const k).continuousWithinAt

/-- The coefficient `C_l` of `ŝ_l(kr)` in the outside wave. -/
noncomputable def waveCos (l : ℕ) (k : ℝ) : ℝ := S.matchWith l (freeC l) (freeC' l) k S.range

/-- The coefficient `D_l` of `ĉ_l(kr)` in the outside wave. -/
noncomputable def waveSin (l : ℕ) (k : ℝ) : ℝ := -S.matchWith l (freeS l) (freeS' l) k S.range

section Outside

variable {S} {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range)
include hk hR

/-- **The partial wave outside the range**: `u_l = C_l ŝ_l(kr) + D_l ĉ_l(kr)`, with the slope to
match. -/
theorem wave_outside (l : ℕ) {r : ℝ} (hr : S.range ≤ r) :
    S.radial l k r = S.waveCos l k * freeS l (k * r) + S.waveSin l k * freeC l (k * r) ∧
      S.radialSlope l k r =
        k * (S.waveCos l k * freeS' l (k * r) + S.waveSin l k * freeC' l (k * r)) := by
  have hw := freeS_mul_freeC'_sub l (mul_ne_zero hk (hR.trans_le hr).ne')
  have c1 : S.waveCos l k = S.matchWith l (freeC l) (freeC' l) k r :=
    (matchWith_eq (fun x => hasDerivAt_freeC l) (fun x => hasDerivAt_freeC' l) hk hR hr).symm
  have c2 : S.waveSin l k = -S.matchWith l (freeS l) (freeS' l) k r := by
    rw [waveSin, matchWith_eq (fun x => hasDerivAt_freeS l) (fun x => hasDerivAt_freeS' l) hk hR hr]
  rw [c1, c2, matchWith, matchWith]
  constructor
  · field_simp
    linear_combination (S.radial l k r * k) * hw
  · field_simp
    linear_combination (S.radialSlope l k r) * hw

/-- The outside wave is never zero. -/
lemma waveCos_sq_add_pos (l : ℕ) : 0 < S.waveCos l k ^ 2 + S.waveSin l k ^ 2 := by
  by_contra h
  have h1 : S.waveCos l k = 0 := by
    nlinarith [sq_nonneg (S.waveCos l k), sq_nonneg (S.waveSin l k)]
  have h2 : S.waveSin l k = 0 := by
    nlinarith [sq_nonneg (S.waveCos l k), sq_nonneg (S.waveSin l k)]
  obtain ⟨e1, e2⟩ := wave_outside hk hR l le_rfl
  rw [h1, h2] at e1 e2
  exact (S.radial_ne_zero_or l k hR S.core_le).elim (fun h => h (by rw [e1]; ring))
    fun h => h (by rw [e2]; ring)

/-- **Far away** the wave is `C_l sin(kr - lπ/2) + D_l cos(kr - lπ/2)`: a shift of the phase by
`δ_l` with `tan δ_l = D_l/C_l`. -/
theorem phase_far (l : ℕ) (hk0 : 0 < k) :
    Tendsto (fun r => S.radial l k r - (S.waveCos l k * Real.sin (k * r - l * (Real.pi / 2)) +
      S.waveSin l k * Real.cos (k * r - l * (Real.pi / 2)))) atTop (𝓝 0) := by
  have hkr : Tendsto (fun r => k * r) atTop atTop := tendsto_id.const_mul_atTop hk0
  have h := (((tendsto_freeS l).comp hkr).const_mul (S.waveCos l k)).add
    (((tendsto_freeC l).comp hkr).const_mul (S.waveSin l k))
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop S.range] with r hr
  rw [(wave_outside hk hR l hr).1]
  simp only [Function.comp]
  ring

end Outside

/-! ## C. The amplitude -/

/-- **The partial amplitude** `f_l = (D/k)/(C - iD) = e^{iδ_l} sin δ_l/k`. -/
noncomputable def partialAmplitude (l : ℕ) (k : ℝ) : ℂ :=
  (S.waveSin l k / k : ℝ) / (S.waveCos l k - Complex.I * S.waveSin l k)

lemma norm_partialAmplitude_sq (l : ℕ) (k : ℝ) : ‖S.partialAmplitude l k‖ ^ 2 =
    (S.waveSin l k / k) ^ 2 / (S.waveCos l k ^ 2 + S.waveSin l k ^ 2) := by
  have h : ‖(S.waveCos l k - Complex.I * S.waveSin l k : ℂ)‖ ^ 2 =
      S.waveCos l k ^ 2 + S.waveSin l k ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [partialAmplitude, norm_div, div_pow, h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The optical theorem of each wave**: `Im f_l = k|f_l|²`. -/
theorem im_partialAmplitude {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) (l : ℕ) :
    (S.partialAmplitude l k).im = k * ‖S.partialAmplitude l k‖ ^ 2 := by
  have hj := (waveCos_sq_add_pos hk hR l).ne'
  have h : ‖(S.waveCos l k - Complex.I * S.waveSin l k : ℂ)‖ ^ 2 =
      S.waveCos l k ^ 2 + S.waveSin l k ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h2 : (S.partialAmplitude l k).im =
      S.waveSin l k / k * S.waveSin l k / (S.waveCos l k ^ 2 + S.waveSin l k ^ 2) := by
    rw [partialAmplitude, Complex.div_im, ← Complex.sq_norm, h]
    simp
    ring
  rw [norm_partialAmplitude_sq, h2]
  field_simp

/-- `|f_l| ≤ |tan δ_l|/k`, in the form without a quotient. -/
theorem norm_partialAmplitude_le {l : ℕ} {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t)
    (hC : S.waveCos l k ≠ 0) (h : |S.waveSin l k| ≤ t * |S.waveCos l k|) :
    ‖S.partialAmplitude l k‖ ≤ t / k := by
  have hC2 : 0 < S.waveCos l k ^ 2 := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_partialAmplitude_sq, div_pow, div_pow, div_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  have h1 : S.waveSin l k ^ 2 ≤ t ^ 2 * S.waveCos l k ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have h2 := mul_nonneg (sq_nonneg t) (sq_nonneg (S.waveSin l k))
  have h3 : S.waveSin l k ^ 2 ≤ t ^ 2 * (S.waveCos l k ^ 2 + S.waveSin l k ^ 2) := by linarith
  calc S.waveSin l k ^ 2 * k ^ 2 ≤ t ^ 2 * (S.waveCos l k ^ 2 + S.waveSin l k ^ 2) * k ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg k)
    _ = _ := by ring

/-! ## D. A bound that does not see the inside -/

/-- The wave `l` **grows at the edge**: `R u_l'(R)/u_l(R) ≥ 1`, or `u_l(R) = 0` as at a hard core.
Written without a quotient. -/
def GrowsAtEdge (l : ℕ) (k : ℝ) : Prop :=
  S.radial l k S.range ^ 2 ≤ S.radial l k S.range * (S.range * S.radialSlope l k S.range)

/-- **The phase shift of a wave that grows at the edge**, for `l + 1` in place of `l`:
`|tan δ_l| ≤ (kR)^{2l+1}/((2l+1)!!(2l-1)!!)` for `kR ≤ 1`. The potential does not occur. -/
theorem abs_waveSin_le {l : ℕ} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range) (hkR : k * S.range ≤ 1)
    (h : S.GrowsAtEdge (l + 1) k) :
    S.waveCos (l + 1) k ≠ 0 ∧ |S.waveSin (l + 1) k| ≤
      (k * S.range) ^ (2 * l + 3) / (((2 * l + 3)‼ : ℕ) * ((2 * l + 1)‼ : ℕ)) *
        |S.waveCos (l + 1) k| := by
  have hx0 : 0 < k * S.range := by positivity
  have hne : S.radial (l + 1) k S.range ≠ 0 ∨ S.range * S.radialSlope (l + 1) k S.range ≠ 0 :=
    (S.radial_ne_zero_or (l + 1) k hR S.core_le).imp_right (mul_ne_zero hR.ne')
  obtain ⟨h1, h2⟩ := free_match_le hx0 hkR l h hne
  have eC : S.waveCos (l + 1) k = (k * S.range)⁻¹ *
      (S.range * S.radialSlope (l + 1) k S.range * freeC (l + 1) (k * S.range) -
        S.radial (l + 1) k S.range * (k * S.range * freeC' (l + 1) (k * S.range))) := by
    rw [waveCos, matchWith]
    field_simp
  have eS : S.waveSin (l + 1) k = (k * S.range)⁻¹ *
      (S.radial (l + 1) k S.range * (k * S.range * freeS' (l + 1) (k * S.range)) -
        S.range * S.radialSlope (l + 1) k S.range * freeS (l + 1) (k * S.range)) := by
    rw [waveSin, matchWith]
    field_simp
    ring
  have hi : 0 < (k * S.range)⁻¹ := inv_pos.2 hx0
  refine ⟨by rw [eC]; exact mul_ne_zero hi.ne' h1, ?_⟩
  rw [eC, eS, abs_mul, abs_mul, abs_of_pos hi]
  exact (mul_le_mul_of_nonneg_left h2 hi.le).trans (le_of_eq (mul_left_comm _ _ _))

/-- **The amplitude of a wave that grows at the edge.** For `l ≥ 1` (here `l + 1`) and `kR ≤ 1`,
`|f_l| ≤ (kR)^{2l+1}/((2l+1)!!(2l-1)!! k)`. -/
theorem norm_partialAmplitude_le_of_grows {l : ℕ} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range)
    (hkR : k * S.range ≤ 1) (h : S.GrowsAtEdge (l + 1) k) :
    ‖S.partialAmplitude (l + 1) k‖ ≤
      (k * S.range) ^ (2 * l + 3) / (((2 * l + 3)‼ : ℕ) * ((2 * l + 1)‼ : ℕ)) / k := by
  obtain ⟨h1, h2⟩ := S.abs_waveSin_le hk hR hkR h
  exact S.norm_partialAmplitude_le hk (by positivity) h1 h2

/-! ## E. The p-wave again -/

/-- For `l = 1` the general amplitude is that of `PWave`. -/
theorem partialAmplitude_one {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) :
    S.partialAmplitude 1 k = S.pAmplitude k := by
  have hx : k * S.range ≠ 0 := mul_ne_zero hk hR.ne'
  have hR0 := hR.ne'
  have e1 : freeS 1 (k * S.range) = ricJ (k * S.range) := by
    rw [freeS, besS_one, ricJ]; field_simp
  have e2 : freeC 1 (k * S.range) = -ricY (k * S.range) := by
    rw [freeC, besC_one, ricY]; field_simp; ring
  have e3 : freeS' 1 (k * S.range) = ricJ' (k * S.range) := by
    have : freeS' 1 (k * S.range) =
      freeS 0 (k * S.range) - ((0 : ℕ) + 1) / (k * S.range) * freeS 1 (k * S.range) := rfl
    rw [this, e1, freeS_zero, ricJ, ricJ']
    push_cast
    field_simp
    ring
  have e4 : freeC' 1 (k * S.range) = -ricY' (k * S.range) := by
    have : freeC' 1 (k * S.range) =
      freeC 0 (k * S.range) - ((0 : ℕ) + 1) / (k * S.range) * freeC 1 (k * S.range) := rfl
    rw [this, e2, freeC_zero, ricY, ricY']
    push_cast
    field_simp
    ring
  have u1 : S.radial 1 k S.range = S.range ^ 2 * S.pWave k S.range := rfl
  have u2 : S.radialSlope 1 k S.range =
      2 * S.range * S.pWave k S.range + S.pFlux k S.range / S.range ^ 2 := by
    have : S.radialSlope 1 k S.range = ((1 : ℕ) + 1) * S.range ^ 1 * S.pWave k S.range +
      S.pFlux k S.range / S.range ^ 2 := rfl
    rw [this]; push_cast; ring
  have h1 : S.waveCos 1 k = S.pCos k := by
    rw [waveCos, matchWith, pCos, pMatch, u1, u2, e2, e4]; ring
  have h2 : S.waveSin 1 k = S.pSin k := by
    rw [waveSin, matchWith, pSin, pMatch, u1, u2, e1, e3]; ring
  rw [partialAmplitude, pAmplitude, h1, h2]

end ShortRange

end PhyslibColdAtoms.Scattering
