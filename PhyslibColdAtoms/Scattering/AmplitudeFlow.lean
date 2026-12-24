/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EdgeGrowth
import PhyslibColdAtoms.Scattering.FreeEnvelope

/-!
# How the amplitude of a partial wave changes along a tail

## Overview

At each distance `r` the wave of angular momentum `l` can be written with the free waves as
`u = A ŝ_l(kr) + B ĉ_l(kr)`, with `A` and `B` that would be constant without a potential. The
amplitude `f(r) = (B/k)/(A - iB)` is the one of the potential cut off at `r`. Along a tail it changes
as

`f'(r) = -U(r) u(r)² / (k² (A - iB)²)`,

so a tail changes it by at most `∫ |U| u²/(k²(A² + B²)) dr`. `FreeEnvelope` bounds `u²/(A² + B²)`.

## Key results

* `TailWave.norm_flow_sub_le` : the bound above, for a measurable tail.
* `TailWave.grows_near`, `TailWave.grows_far` : a wave that grows at `R` keeps growing up to
  `kr = 1`, and does not turn round before the turning point, if `r²|U| ≤ 1/4` in the tail.
* `TailWave.norm_flow_le` : **for `|U| ≤ D/r⁶`** the amplitude beyond `a` changes by at most
  `D k² (c₁/a + c₂ k)`, with constants `c₁`, `c₂` that fall fast enough with `l` to be summed.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval Nat

/-- A wave `u'' = (l(l+1)/r² + U - k²) u` on `[R, ∞)`. -/
structure TailWave (U : ℝ → ℝ) (l : ℕ) (k R : ℝ) (u p : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ r, R ≤ r → HasDerivAt u (p r) r
  ac : ∀ b, R ≤ b → AbsolutelyContinuousOnInterval p R b
  eq : ∀ᵐ r, R < r → HasDerivAt p ((l * (l + 1) / r ^ 2 + (U r - k ^ 2)) * u r) r
  ne : ∀ r, R ≤ r → u r ≠ 0 ∨ p r ≠ 0

/-- The factor of `ŝ_l(kr)`. -/
noncomputable def sFactor (l : ℕ) (k : ℝ) (u p : ℝ → ℝ) (r : ℝ) : ℝ :=
  (p r * freeC l (k * r) - u r * (k * freeC' l (k * r))) / k

/-- The factor of `ĉ_l(kr)`. -/
noncomputable def cFactor (l : ℕ) (k : ℝ) (u p : ℝ → ℝ) (r : ℝ) : ℝ :=
  -((p r * freeS l (k * r) - u r * (k * freeS' l (k * r))) / k)

/-- The amplitude `(B/k)/(A - iB)` of the potential up to `r`. -/
noncomputable def flow (l : ℕ) (k : ℝ) (u p : ℝ → ℝ) (r : ℝ) : ℂ :=
  (cFactor l k u p r / k : ℝ) / (sFactor l k u p r - Complex.I * cFactor l k u p r)

lemma eq_freeMix (l : ℕ) {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) (u p : ℝ → ℝ) :
    u r = freeMix l (sFactor l k u p r) (cFactor l k u p r) (k * r) ∧
      p r = k * freeMix' l (sFactor l k u p r) (cFactor l k u p r) (k * r) := by
  have hw := freeS_mul_freeC'_sub l (mul_ne_zero hk hr)
  constructor
  · rw [freeMix, sFactor, cFactor]
    field_simp
    linear_combination (u r * k) * hw
  · rw [freeMix', sFactor, cFactor]
    field_simp
    linear_combination (p r) * hw

/-! ## A. Two functions that push each other up -/

/-- If `v' = α y + δ v` and `y' = β v + ε y` with coefficients between `0` and `K` and both start
`≥ 0`, both stay `≥ 0`. -/
lemma pair_nonneg {v y α β δ ε : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (cv : AbsolutelyContinuousOnInterval v a b) (cy : AbsolutelyContinuousOnInterval y a b)
    (dv : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt v (α r * y r + δ r * v r) r)
    (dy : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt y (β r * v r + ε r * y r) r)
    (hα : ∀ r ∈ Ioo a b, 0 ≤ α r ∧ α r ≤ K) (hδ : ∀ r ∈ Ioo a b, 0 ≤ δ r ∧ δ r ≤ K)
    (hβ : ∀ r ∈ Ioo a b, 0 ≤ β r ∧ β r ≤ K) (hε : ∀ r ∈ Ioo a b, 0 ≤ ε r ∧ ε r ≤ K)
    (h0 : 0 ≤ v a) (h1 : 0 ≤ y a) : ∀ r ∈ Icc a b, 0 ≤ v r ∧ 0 ≤ y r := by
  intro r hr
  have hab : a ≤ b := hr.1.trans hr.2
  set c : ℝ → ℝ := fun r => max a (min b r) with hc
  have cc : Continuous c := by fun_prop
  have hcm : ∀ r, c r ∈ uIcc a b := fun r => by
    rw [uIcc_of_le hab]; exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hce : ∀ r ∈ Icc a b, c r = r := fun r hr => by
    simp only [hc]; rw [min_eq_right hr.2, max_eq_right hr.1]
  have cv' : Continuous fun r => v (c r) := cv.continuousOn.comp_continuous cc hcm
  have cy' : Continuous fun r => y (c r) := cy.continuousOn.comp_continuous cc hcm
  set f : ℝ → ℝ := fun r => max (-v (c r)) 0 + max (-y (c r)) 0 with hf
  have cf : Continuous f := (cv'.neg.max continuous_const).add (cy'.neg.max continuous_const)
  -- one side of the estimate
  have side : ∀ {v y α δ : ℝ → ℝ}, AbsolutelyContinuousOnInterval v a b →
      Continuous (fun r => max (-v (c r)) 0 + max (-y (c r)) 0) →
      (∀ᵐ r, r ∈ Ioo a b → HasDerivAt v (α r * y r + δ r * v r) r) →
      (∀ r ∈ Ioo a b, 0 ≤ α r ∧ α r ≤ K) → (∀ r ∈ Ioo a b, 0 ≤ δ r ∧ δ r ≤ K) → 0 ≤ v a →
      ∀ r ∈ Icc a b,
      max (-v (c r)) 0 ≤ K * ∫ s in a..r, (max (-v (c s)) 0 + max (-y (c s)) 0) := by
    intro v y α δ cv cf dv hα hδ h0 r hr
    have hsub : uIcc a r ⊆ uIcc a b := by
      rw [uIcc_of_le hr.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hr.2
    have cvr := cv.mono hsub
    have e1 := cvr.integral_deriv_eq_sub
    have i1 := cvr.intervalIntegrable_deriv
    have i2 := (cf.const_mul K).intervalIntegrable (μ := volume) a r
    have hI : 0 ≤ ∫ s in a..r, (max (-v (c s)) 0 + max (-y (c s)) 0) :=
      intervalIntegral.integral_nonneg hr.1 fun _ _ =>
        add_nonneg (le_max_right _ _) (le_max_right _ _)
    refine max_le ?_ (mul_nonneg hK hI)
    rw [hce r hr, ← intervalIntegral.integral_const_mul]
    have h3 : -(∫ s in a..r, deriv v s) ≤
        ∫ s in a..r, K * (max (-v (c s)) 0 + max (-y (c s)) 0) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_ae_restrict hr.1 i1.neg i2 ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      have ne1 : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
      have ne2 : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
      filter_upwards [dv, ne1, ne2] with s hs n1 n2 hsr
      have hso : s ∈ Ioo a b := ⟨hsr.1.lt_of_ne' n1, (hsr.2.trans hr.2).lt_of_ne n2⟩
      change -deriv v s ≤ _
      rw [(hs hso).deriv, hce s ⟨hsr.1, hsr.2.trans hr.2⟩]
      have part : ∀ {t A : ℝ}, 0 ≤ A ∧ A ≤ K → -(A * t) ≤ K * max (-t) 0 := fun {t A} hA => by
        have h6 := le_max_left (-t) 0
        have h7 := le_max_right (-t) 0
        nlinarith [mul_le_mul_of_nonneg_left h6 hA.1, mul_le_mul_of_nonneg_right hA.2 h7]
      have h4 := part (t := y s) (hα s hso)
      have h5 := part (t := v s) (hδ s hso)
      rw [mul_add]
      linarith
    linarith
  have hint : ∀ r ∈ Icc a b, f r ≤ 0 + 2 * K * ∫ s in a..r, f s := fun r hr => by
    have h2 := side cv cf dv hα hδ h0 r hr
    have h3 := side cy ((cy'.neg.max continuous_const).add (cv'.neg.max continuous_const))
      dy hβ hε h1 r hr
    have e : ∫ s in a..r, (max (-y (c s)) 0 + max (-v (c s)) 0) = ∫ s in a..r, f s := by
      simp only [hf, add_comm]
    rw [e] at h3
    simp only [hf] at h2 h3 ⊢
    linarith
  have h2 := le_mul_exp_of_le_integral cf (by positivity) hint hr
  rw [zero_mul] at h2
  simp only [hf, hce r hr] at h2
  have h3 := le_max_right (-v r) 0
  have h4 := le_max_right (-y r) 0
  have h5 := le_max_left (-v r) 0
  have h6 := le_max_left (-y r) 0
  exact ⟨by linarith, by linarith⟩

/-- The inverse of a positive absolutely continuous function. -/
lemma ac_inv {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hpos : ∀ x ∈ uIcc a b, 0 < f x) :
    AbsolutelyContinuousOnInterval (fun x => (f x)⁻¹) a b := by
  obtain ⟨z, hz, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hf.continuousOn
  have hm := hpos z hz
  have hL : LipschitzOnWith (Real.toNNReal ((f z ^ 2)⁻¹)) (fun t : ℝ => t⁻¹) (Ici (f z)) := by
    refine (convex_Ici (f z)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t => -(t ^ 2)⁻¹) (fun t ht => (hasDerivAt_inv (hm.trans_le ht).ne').hasDerivWithinAt)
      fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_neg, Real.norm_of_nonneg (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    have ht : f z ≤ t := ht
    gcongr
  exact hL.comp_absolutelyContinuousOnInterval (fun x hx => hmin hx) hf

namespace TailWave

variable {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}

lemma neg (h : TailWave U l k R u p) : TailWave U l k R (fun r => -u r) fun r => -p r where
  hasDerivAt r hr := (h.hasDerivAt r hr).neg
  ac b hb := (h.ac b hb).neg
  eq := by
    filter_upwards [h.eq] with r hr h1
    exact (hr h1).neg.congr_deriv (by ring)
  ne r hr := (h.ne r hr).imp neg_ne_zero.2 neg_ne_zero.2

lemma ac_slope (h : TailWave U l k R u p) {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval p a b := by
  refine (h.ac b (ha.trans hab)).mono ?_
  rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
  exact Icc_subset_Icc_left ha

lemma ac_value (h : TailWave U l k R u p) {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval u a b :=
  absolutelyContinuous_of_hasDerivAt (fun x hx => h.hasDerivAt x (by
    rw [uIcc_of_le hab] at hx; exact ha.trans hx.1)) (h.ac_slope ha hab).continuousOn

/-! ## B. The amplitude along the tail -/

section Flow

variable (h : TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R)
include h hk hR

lemma factors_pos {r : ℝ} (hr : R ≤ r) :
    0 < sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2 := by
  obtain ⟨h1, h2⟩ := eq_freeMix l hk.ne' (hR.trans_le hr).ne' u p
  by_contra hcon
  have h3 : sFactor l k u p r = 0 := by
    nlinarith [sq_nonneg (sFactor l k u p r), sq_nonneg (cFactor l k u p r)]
  have h4 : cFactor l k u p r = 0 := by
    nlinarith [sq_nonneg (sFactor l k u p r), sq_nonneg (cFactor l k u p r)]
  rw [h3, h4] at h1 h2
  exact (h.ne r hr).elim (fun h => h (by rw [h1, freeMix]; ring))
    fun h => h (by rw [h2, freeMix']; ring)

/-- The two factors are absolutely continuous and change by `U u ĉ/k` and `-U u ŝ/k`. -/
lemma factors_deriv {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) :
    (AbsolutelyContinuousOnInterval (sFactor l k u p) a b ∧
      AbsolutelyContinuousOnInterval (cFactor l k u p) a b) ∧
    ∀ᵐ r, r ∈ Ioo a b → HasDerivAt (sFactor l k u p) (U r * u r * freeC l (k * r) / k) r ∧
      HasDerivAt (cFactor l k u p) (-(U r * u r * freeS l (k * r) / k)) r := by
  have lin : ∀ x, HasDerivAt (fun r => k * r) k x := fun x => by
    simpa using (hasDerivAt_id x).const_mul k
  have d1 : ∀ {f f' : ℝ → ℝ}, (∀ x, x ≠ 0 → HasDerivAt f (f' x) x) → ∀ x, x ≠ 0 →
      HasDerivAt (fun r => f (k * r)) (f' (k * x) * k) x := fun hf x hx =>
    (hf _ (mul_ne_zero hk.ne' hx)).comp x (lin x)
  have hne : ∀ x ∈ uIcc a b, x ≠ 0 := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact (hR.trans_le (ha.trans hx.1)).ne'
  have ac1 : ∀ {f f' f'' : ℝ → ℝ}, (∀ x, x ≠ 0 → HasDerivAt f (f' x) x) →
      (∀ x, x ≠ 0 → HasDerivAt f' (f'' x) x) →
      AbsolutelyContinuousOnInterval (fun r => f (k * r)) a b := fun hf hf' =>
    absolutelyContinuous_of_hasDerivAt (fun x hx => d1 hf x (hne x hx)) fun x hx =>
      ((d1 hf' x (hne x hx)).continuousAt.mul continuousAt_const).continuousWithinAt
  have s0 := fun x (hx : x ≠ 0) => hasDerivAt_freeS l hx
  have s1 := fun x (hx : x ≠ 0) => hasDerivAt_freeS' l hx
  have c0 := fun x (hx : x ≠ 0) => hasDerivAt_freeC l hx
  have c1 := fun x (hx : x ≠ 0) => hasDerivAt_freeC' l hx
  have aS := ac1 s0 s1
  have aC := ac1 c0 c1
  have ac2 : ∀ {f f' g : ℝ → ℝ}, (∀ x, x ≠ 0 → HasDerivAt f (f' x) x) →
      (∀ x, x ≠ 0 → HasDerivAt g ((l * (l + 1) / x ^ 2 - 1) * f x) x) →
      AbsolutelyContinuousOnInterval (fun r => k * g (k * r)) a b := fun {f f' g} hf hg => by
    refine AbsolutelyContinuousOnInterval.const_mul k ?_
    refine absolutelyContinuous_of_hasDerivAt (fun x hx => d1 hg x (hne x hx)) fun x hx => ?_
    have hx0 := hne x hx
    have e1 : ContinuousAt (fun r : ℝ => (l : ℝ) * (l + 1) / (k * r) ^ 2 - 1) x := by
      refine (continuousAt_const.div ((continuousAt_const.mul continuousAt_id).pow 2) ?_).sub
        continuousAt_const
      exact pow_ne_zero 2 (mul_ne_zero hk.ne' hx0)
    exact ((e1.mul (d1 hf x hx0).continuousAt).mul continuousAt_const).continuousWithinAt
  have aS' := ac2 s0 s1
  have aC' := ac2 c0 c1
  have hu := h.ac_value ha hab
  have hp := h.ac_slope ha hab
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := ((hp.mul aC).sub (hu.mul aC')).const_mul k⁻¹
    refine this.congr fun r _ => ?_
    simp only [sFactor, Pi.sub_apply, Pi.mul_apply]
    field_simp
  · have := ((hp.mul aS).sub (hu.mul aS')).const_mul (-k⁻¹)
    refine this.congr fun r _ => ?_
    simp only [cFactor, Pi.sub_apply, Pi.mul_apply]
    field_simp
  · filter_upwards [h.eq] with r hr hrab
    have hr0 : r ≠ 0 := (hR.trans_le (ha.trans hrab.1.le)).ne'
    have e1 := hr (ha.trans_lt hrab.1)
    have e2 := h.hasDerivAt r (ha.trans hrab.1.le)
    have hk0 := hk.ne'
    constructor
    · refine (((e1.mul (d1 c0 r hr0)).sub (e2.mul ((d1 c1 r hr0).const_mul k))).div_const
        k).congr_deriv ?_
      field_simp
      ring
    · refine (((e1.mul (d1 s0 r hr0)).sub (e2.mul ((d1 s1 r hr0).const_mul k))).div_const
        k).neg.congr_deriv ?_
      field_simp
      ring

/-- **The change of the amplitude along a tail** is at most `∫ |U| u²/(k²(A² + B²)) dr`; stated with
any integrable bound `G` of the integrand. -/
theorem norm_flow_sub_le {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume a b)
    (hle : ∀ r ∈ Ioo a b, |U r| * u r ^ 2 ≤
      G r * (k ^ 2 * (sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2))) :
    ‖flow l k u p b - flow l k u p a‖ ≤ ∫ r in a..b, G r := by
  obtain ⟨⟨aA, aB⟩, hd⟩ := h.factors_deriv hk hR ha hab
  set A := sFactor l k u p with hA
  set B := cFactor l k u p with hB
  have hN : ∀ r ∈ uIcc a b, 0 < (A * A + B * B) r := fun r hr => by
    rw [uIcc_of_le hab] at hr
    have := h.factors_pos hk hR (ha.trans hr.1)
    simp only [Pi.add_apply, Pi.mul_apply]
    nlinarith
  have aN := (aA.mul aA).add (aB.mul aB)
  have aQ := ac_inv aN hN
  -- real and imaginary part
  have eF : ∀ r ∈ uIcc a b, flow l k u p r =
      ((A r * B r * ((A * A + B * B) r)⁻¹ / k : ℝ) : ℂ) +
        ((B r * B r * ((A * A + B * B) r)⁻¹ / k : ℝ) : ℂ) * Complex.I := fun r hr => by
    have h1 := hN r hr
    simp only [Pi.add_apply, Pi.mul_apply] at h1 ⊢
    have h2 : (A r - Complex.I * B r : ℂ) ≠ 0 := fun h0 => by
      have e1 := congrArg Complex.re h0
      have e2 := congrArg Complex.im h0
      simp at e1 e2
      rw [e1, e2] at h1
      simp at h1
    have h3 : ((A r : ℂ) * A r + B r * B r) ≠ 0 := by exact_mod_cast h1.ne'
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have e0 : flow l k u p r = (B r / k : ℝ) / (A r - Complex.I * B r) := rfl
    rw [e0, div_eq_iff h2]
    have hn := inv_mul_cancel₀ h3
    push_cast
    linear_combination (-(B r / k : ℂ)) * hn +
      (B r / k * ((A r : ℂ) * A r + B r * B r)⁻¹ * B r ^ 2 : ℂ) * Complex.I_sq
  -- it is enough to look along one direction of the complex plane
  set Δ := flow l k u p b - flow l k u p a with hΔ
  have dir : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → x * Δ.re + y * Δ.im ≤ ∫ r in a..b, G r := by
    intro x y hxy
    have aG₁ := (((aA.mul aB).const_mul x).add ((aB.mul aB).const_mul y)).mul aQ |>.const_mul k⁻¹
    set G₁ : ℝ → ℝ := fun r => k⁻¹ * (((fun r => x * (A * B) r) + fun r => y * (B * B) r) *
      fun r => ((A * A + B * B) r)⁻¹) r with hG₁
    have aG₁' : AbsolutelyContinuousOnInterval G₁ a b := aG₁
    have e1 := aG₁'.integral_deriv_eq_sub
    have e2 : G₁ b - G₁ a = x * Δ.re + y * Δ.im := by
      rw [hΔ, eF b right_mem_uIcc, eF a left_mem_uIcc]
      simp only [hG₁, Pi.add_apply, Pi.mul_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [← e2, ← e1]
    refine intervalIntegral.integral_mono_ae_restrict hab aG₁'.intervalIntegrable_deriv hG ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have ne1 : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
    have ne2 : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
    filter_upwards [hd, ne1, ne2] with r hr n1 n2 hrI
    have hro : r ∈ Ioo a b := ⟨hrI.1.lt_of_ne' n1, hrI.2.lt_of_ne n2⟩
    obtain ⟨dA, dB⟩ := hr hro
    have hNr := hN r (by rw [uIcc_of_le hab]; exact hrI)
    have dN := ((dA.mul dA).add (dB.mul dB)).inv hNr.ne'
    have dG₁ := (((((dA.mul dB).const_mul x).add ((dB.mul dB).const_mul y)).mul dN).const_mul k⁻¹)
    have e3 : deriv G₁ r = _ := dG₁.deriv
    rw [e3]
    have hu : u r = A r * freeS l (k * r) + B r * freeC l (k * r) :=
      (eq_freeMix l hk.ne' (hR.trans_le (ha.trans hrI.1)).ne' u p).1
    have h5 := hle r hro
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply] at hNr ⊢
    set N := A r * A r + B r * B r with hNdef
    have e4 : k⁻¹ * ((x * (U r * u r * freeC l (k * r) / k * B r +
          A r * -(U r * u r * freeS l (k * r) / k)) +
        y * (-(U r * u r * freeS l (k * r) / k) * B r +
          B r * -(U r * u r * freeS l (k * r) / k))) * N⁻¹ +
        (x * (A r * B r) + y * (B r * B r)) *
          (-(U r * u r * freeC l (k * r) / k * A r + A r * (U r * u r * freeC l (k * r) / k) +
            (-(U r * u r * freeS l (k * r) / k) * B r +
              B r * -(U r * u r * freeS l (k * r) / k))) / N ^ 2)) =
        -(U r * u r ^ 2 * (x * (A r ^ 2 - B r ^ 2) + y * (2 * A r * B r))) / (k ^ 2 * N ^ 2) := by
      have hN0 := hNr.ne'
      have hk0 := hk.ne'
      rw [eq_div_iff (by positivity)]
      field_simp
      rw [hNdef, hu]
      ring
    refine (le_of_eq e4).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h6 : |x * (A r ^ 2 - B r ^ 2) + y * (2 * A r * B r)| ≤ N := by
      refine abs_le_of_sq_le_sq ?_ hNr.le
      have h7 : (x * (A r ^ 2 - B r ^ 2) + y * (2 * A r * B r)) ^ 2 ≤
          (x ^ 2 + y ^ 2) * ((A r ^ 2 - B r ^ 2) ^ 2 + (2 * A r * B r) ^ 2) := by
        nlinarith [sq_nonneg (x * (2 * A r * B r) - y * (A r ^ 2 - B r ^ 2))]
      have h8 : (A r ^ 2 - B r ^ 2) ^ 2 + (2 * A r * B r) ^ 2 = N ^ 2 := by rw [hNdef]; ring
      rw [h8] at h7
      nlinarith [sq_nonneg N]
    have h9 : -(U r * u r ^ 2 * (x * (A r ^ 2 - B r ^ 2) + y * (2 * A r * B r))) ≤
        |U r| * u r ^ 2 * N := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u r))]
      exact mul_le_mul_of_nonneg_left h6 (by positivity)
    refine h9.trans ?_
    have h10 := mul_le_mul_of_nonneg_right h5 hNr.le
    refine h10.trans (le_of_eq ?_)
    rw [hNdef]; ring
  by_cases h0 : ‖Δ‖ = 0
  · rw [h0]
    simpa using dir 0 0 (by norm_num)
  · have h1 : ‖Δ‖ ^ 2 = Δ.re ^ 2 + Δ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 := dir (Δ.re / ‖Δ‖) (Δ.im / ‖Δ‖) (by
      rw [div_pow, div_pow, ← add_div, ← h1, div_self (pow_ne_zero 2 h0)])
    refine le_trans (le_of_eq ?_) h2
    field_simp
    linarith

end Flow

/-! ## C. Growth persists -/

/-- One of `(u, p)` and `(-u, -p)` starts with both signs right. -/
lemma sign_cases {c₀ u₀ p₀ R : ℝ} (hR : 0 < R)
    (hg : c₀ * u₀ ^ 2 ≤ u₀ * (R * p₀)) :
    (0 ≤ u₀ ∧ 0 ≤ R * p₀ - c₀ * u₀) ∨ (0 ≤ -u₀ ∧ 0 ≤ R * (-p₀) - c₀ * (-u₀)) := by
  rcases lt_trichotomy u₀ 0 with h | h | h
  · right
    refine ⟨by linarith, ?_⟩
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos_of_neg_of_neg h hcon]
  · subst h
    rcases le_total 0 p₀ with hp | hp
    · left; exact ⟨le_rfl, by nlinarith⟩
    · right; exact ⟨by simp, by nlinarith⟩
  · left
    refine ⟨h.le, ?_⟩
    by_contra hcon
    push Not at hcon
    nlinarith [mul_neg_of_pos_of_neg h hcon]

section Growth

variable (h : TailWave U l k R u p) (hR : 0 < R) (hU : ∀ r, R < r → r ^ 2 * |U r| ≤ 1 / 4)
include h hR hU

/-- `r p - c u` and `u` push each other up while `r²W + c(1-c) ≥ 0`. -/
lemma grows_of {c₀ a b : ℝ} (hc : 0 ≤ c₀) (hc1 : c₀ ≤ 1) (ha : R ≤ a)
    (hW : ∀ r ∈ Ioo a b, 0 ≤ l * (l + 1) + r ^ 2 * (U r - k ^ 2) + c₀ * (1 - c₀))
    (hg : c₀ * u a ^ 2 ≤ u a * (a * p a)) :
    ∀ r ∈ Icc a b, c₀ * u r ^ 2 ≤ u r * (r * p r) := by
  intro r hr
  have hab := hr.1.trans hr.2
  have ha0 : 0 < a := hR.trans_le ha
  have key : ∀ {u p : ℝ → ℝ}, TailWave U l k R u p → 0 ≤ u a → 0 ≤ a * p a - c₀ * u a →
      c₀ * u r ^ 2 ≤ u r * (r * p r) := by
    intro u p h h0 h1
    have au := h.ac_value ha hab
    have ap := h.ac_slope ha hab
    have aid : AbsolutelyContinuousOnInterval (fun r : ℝ => r) a b :=
      absolutelyContinuous_of_hasDerivAt (fun x _ => hasDerivAt_id' x) continuousOn_const
    have ay : AbsolutelyContinuousOnInterval (fun r => r * p r - c₀ * u r) a b :=
      (aid.mul ap).sub (au.const_mul c₀)
    set L : ℝ := l * (l + 1) with hL
    have hL0 : 0 ≤ L := by positivity
    have h2 := pair_nonneg (v := u) (y := fun r => r * p r - c₀ * u r) (α := fun r => 1 / r)
      (δ := fun r => c₀ / r) (β := fun r => (L + r ^ 2 * (U r - k ^ 2) + c₀ * (1 - c₀)) / r)
      (ε := fun r => (1 - c₀) / r) (K := (L + 2) / a) (by positivity) au ay ?_ ?_ ?_ ?_ ?_ ?_
      h0 h1 r hr
    · nlinarith [mul_nonneg h2.1 h2.2]
    · refine ae_of_all _ fun s hs => ?_
      have hs0 : 0 < s := ha0.trans hs.1
      refine (h.hasDerivAt s (ha.trans hs.1.le)).congr_deriv ?_
      field_simp
      ring
    · filter_upwards [h.eq] with s hs hsab
      have hs0 : 0 < s := ha0.trans hsab.1
      refine (((hasDerivAt_id' s).mul (hs (ha.trans_lt hsab.1))).sub
        ((h.hasDerivAt s (ha.trans hsab.1.le)).const_mul c₀)).congr_deriv ?_
      rw [hL]
      field_simp
      ring
    · intro s hs
      have hs0 : 0 < s := ha0.trans hs.1
      refine ⟨by positivity, ?_⟩
      have := hs.1.le
      gcongr
      linarith
    · intro s hs
      have hs0 : 0 < s := ha0.trans hs.1
      refine ⟨by positivity, ?_⟩
      have := hs.1.le
      gcongr
      linarith
    · intro s hs
      have hs0 : 0 < s := ha0.trans hs.1
      refine ⟨div_nonneg (hW s hs) hs0.le, ?_⟩
      have h3 := hU s (ha.trans_lt hs.1)
      have h4 : s ^ 2 * U s ≤ s ^ 2 * |U s| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg s)
      have h5 : 0 ≤ s ^ 2 * k ^ 2 := by positivity
      have h6 : c₀ * (1 - c₀) ≤ 1 := by nlinarith
      have := hs.1.le
      have h7 : L + s ^ 2 * (U s - k ^ 2) + c₀ * (1 - c₀) ≤ L + 2 := by linarith [mul_sub (s ^ 2) (U s) (k ^ 2)]
      exact div_le_div₀ (by positivity) h7 ha0 this
    · intro s hs
      have hs0 : 0 < s := ha0.trans hs.1
      refine ⟨div_nonneg (by linarith) hs0.le, ?_⟩
      have := hs.1.le
      gcongr
      linarith
  rcases sign_cases ha0 hg with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact key h h0 h1
  · have h2 := key h.neg h0 h1
    nlinarith

/-- **While `kr ≤ 1`** a wave with `l ≥ 1` keeps `r u'/u ≥ 1`. -/
theorem grows_near (hl : 1 ≤ l) (hk : 0 ≤ k) (hg : u R ^ 2 ≤ u R * (R * p R)) {r : ℝ}
    (hr : R ≤ r) (hkr : k * r ≤ 1) : u r ^ 2 ≤ u r * (r * p r) := by
  have h1 := h.grows_of hR hU (c₀ := 1) zero_le_one le_rfl le_rfl (b := r) (fun s hs => ?_)
    (by rwa [one_mul]) r (right_mem_Icc.2 hr)
  · rwa [one_mul] at h1
  · have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hs0 : 0 < s := hR.trans hs.1
    have h2 := hU s hs.1
    have h3 : -(s ^ 2 * |U s|) ≤ s ^ 2 * U s := by
      have := neg_abs_le (U s)
      nlinarith [sq_nonneg s]
    have h4 : (k * s) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_left hs.2.le hk).trans hkr)
    nlinarith

/-- **Before the turning point** `(kr)² ≤ l(l+1)` a wave that grows does not turn round. -/
theorem grows_far {a : ℝ} (ha : R ≤ a) (hg : u a ^ 2 ≤ u a * (a * p a)) {r : ℝ} (hr : a ≤ r)
    (hk : 0 ≤ k) (hkr : (k * r) ^ 2 ≤ l * (l + 1)) : 0 ≤ u r * p r := by
  have ha0 := hR.trans_le ha
  have h1 := h.grows_of hR hU (c₀ := 1 / 2) (by norm_num) (by norm_num) ha (b := r) (fun s hs => ?_)
    (by nlinarith [sq_nonneg (u a)]) r (right_mem_Icc.2 hr)
  · have hr0 : 0 < r := ha0.trans_le hr
    have h2 : 0 ≤ r * (u r * p r) := by nlinarith [sq_nonneg (u r)]
    exact nonneg_of_mul_nonneg_right h2 hr0
  · have hs0 : 0 < s := ha0.trans hs.1
    have h2 := hU s (ha.trans_lt hs.1)
    have h3 : -(s ^ 2 * |U s|) ≤ s ^ 2 * U s := by
      have := neg_abs_le (U s)
      nlinarith [sq_nonneg s]
    have h4 : (k * s) ^ 2 ≤ (k * r) ^ 2 := by
      have := hs.2.le
      gcongr
    nlinarith

end Growth

/-! ## D. A tail `|U| ≤ D/r⁶` -/

/-- The constant for `kr ≤ 1`. -/
noncomputable def nearC (l : ℕ) : ℝ := 25 / 4 / ((2 * l + 1)‼ : ℕ) ^ 2

/-- The constant for `kr ≥ 1`. -/
noncomputable def farC (l : ℕ) : ℝ := 320 / Real.sqrt (l * (l + 1)) ^ 3

lemma nearC_nonneg (l : ℕ) : 0 ≤ nearC l := by unfold nearC; positivity

lemma farC_nonneg (l : ℕ) : 0 ≤ farC l := by unfold farC; positivity

section Six

variable {D : ℝ} (h : TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1)
  (hD : ∀ r, R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (hl : 1 ≤ l)
  (hg : u R ^ 2 ≤ u R * (R * p R))

include hR hD hDR in
lemma tail_small (r : ℝ) (hr : R < r) : r ^ 2 * |U r| ≤ 1 / 4 := by
  have hr0 : 0 < r := hR.trans hr
  have h1 := mul_le_mul_of_nonneg_left (hD r hr) (sq_nonneg r)
  refine h1.trans ?_
  have h2 : r ^ 2 * (D / r ^ 6) = D / r ^ 4 := by field_simp
  rw [h2, div_le_iff₀ (by positivity)]
  have : R ^ 4 ≤ r ^ 4 := by have := hr.le; gcongr
  linarith

include h hk hR hD hDR hl hg

omit hk in
lemma grows_at (hk : 0 ≤ k) {r : ℝ} (hr : R ≤ r) (hkr : k * r ≤ 1) :
    u r ^ 2 ≤ u r * (r * p r) :=
  h.grows_near hR (tail_small hR hD hDR) hl hk hg hr hkr

/-- The size of the wave for `kr ≤ 1`. -/
lemma sq_near {r : ℝ} (hr : R ≤ r) (hkr : k * r ≤ 1) : u r ^ 2 ≤
    nearC l * (k * r) ^ (2 * l + 2) * (sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2) := by
  have hr0 := hR.trans_le hr
  obtain ⟨e1, e2⟩ := eq_freeMix l hk.ne' hr0.ne' u p
  have h1 := h.grows_at hR hD hDR hl hg hk.le hr hkr
  have h3 : r * p r = k * r * freeMix' l (sFactor l k u p r) (cFactor l k u p r) (k * r) := by
    conv_lhs => rw [e2]
    ring
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h2 := sq_le_near (A := sFactor (m + 1) k u p r) (B := cFactor (m + 1) k u p r) m
    (mul_pos hk hr0) hkr (by rw [← e1, ← h3]; exact h1)
  rw [← e1] at h2
  refine h2.trans (le_of_eq ?_)
  rw [nearC, show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show 2 * (m + 1) + 2 = 2 * m + 4 by ring]
  ring

include hkR in
/-- The size of the wave for `kr ≥ 1`. -/
lemma sq_far {r : ℝ} (hr : R ≤ r) (hkr : 1 ≤ k * r) : u r ^ 2 ≤
    farC l * (k * r) ^ 4 * (sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2) := by
  have hr0 := hR.trans_le hr
  obtain ⟨e1, e2⟩ := eq_freeMix l hk.ne' hr0.ne' u p
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set s := Real.sqrt (l * (l + 1)) with hs
  have hs2 : s ^ 2 = l * (l + 1) := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hk1 : R ≤ 1 / k := by rw [le_div_iff₀ hk, mul_comm]; exact hkR
  have h1 : s ≤ k * r ∨ 0 ≤ freeMix l (sFactor l k u p r) (cFactor l k u p r) (k * r) *
      freeMix' l (sFactor l k u p r) (cFactor l k u p r) (k * r) := by
    rcases le_total s (k * r) with h2 | h2
    · exact Or.inl h2
    · right
      have h3 := h.grows_at hR hD hDR hl hg hk.le hk1 (by field_simp; exact le_rfl)
      have h4 := h.grows_far hR (tail_small hR hD hDR) hk1 h3 (r := r)
        (by rw [div_le_iff₀ hk, mul_comm]; exact hkr) hk.le
        (by rw [← hs2]; exact pow_le_pow_left₀ (by positivity) h2 2)
      rw [← e1]
      have h5 : u r * p r = k * (u r *
          freeMix' l (sFactor l k u p r) (cFactor l k u p r) (k * r)) := by
        conv_lhs => rw [e2]
        ring
      rw [h5] at h4
      exact nonneg_of_mul_nonneg_right h4 hk
  have h2 := sq_le_envelope hl hs0 hs2 hkr h1
  rw [← e1] at h2
  refine h2.trans (le_of_eq ?_)
  rw [farC, ← hs]
  ring

omit h hk hR hD hDR hl hg in
lemma integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (C : ℝ) :
    IntervalIntegrable (fun r : ℝ => C / r ^ 2) volume a b ∧
      ∫ r in a..b, C / r ^ 2 = C * (1 / a - 1 / b) := by
  have hne : ∀ x ∈ uIcc a b, x ≠ 0 := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact (ha.trans_le hx.1).ne'
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun r : ℝ => -(C / r)) (C / x ^ 2) x := fun x hx => by
    refine ((hasDerivAt_const x C).div (hasDerivAt_id' x) (hne x hx)).neg.congr_deriv ?_
    ring
  have hi : IntervalIntegrable (fun r : ℝ => C / r ^ 2) volume a b :=
    (continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero 2 (hne x hx)).intervalIntegrable
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

omit h hk hR hkR hD hDR hl hg in
/-- From a bound of `u²` to one of `|U| u²`. -/
lemma weight_le {r E N : ℝ} (hr : 0 < r) (hUr : |U r| ≤ D / r ^ 6)
    (hu : u r ^ 2 ≤ E * N) (hk : 0 < k) :
    |U r| * u r ^ 2 ≤ D * E / (r ^ 6 * k ^ 2) * (k ^ 2 * N) := by
  have h1 := mul_le_mul hUr hu (sq_nonneg _) ((abs_nonneg _).trans hUr)
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- The change for `kr ≤ 1`, for `l ≥ 1`. -/
theorem norm_flow_near_le {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) (hb : k * b ≤ 1) :
    ‖flow l k u p b - flow l k u p a‖ ≤ D * nearC l * k ^ 2 * (1 / a - 1 / b) := by
  have ha0 := hR.trans_le ha
  obtain ⟨hi, he⟩ := integral_inv_sq ha0 hab (D * nearC l * k ^ 2)
  rw [← he]
  refine h.norm_flow_sub_le hk hR ha hab hi fun r hr => ?_
  have hrR : R < r := ha.trans_lt hr.1
  have hr0 : 0 < r := hR.trans hrR
  have hkr : k * r ≤ 1 := (mul_le_mul_of_nonneg_left hr.2.le hk.le).trans hb
  have hN := (h.factors_pos hk hR hrR.le).le
  have h1 := h.sq_near hk hR hD hDR hl hg hrR.le hkr
  have h2 : u r ^ 2 ≤ nearC l * (k * r) ^ 4 *
      (sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2) := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (nearC_nonneg l)) hN)
    exact pow_le_pow_of_le_one (by positivity) hkr (by omega)
  refine (weight_le hr0 (hD r hrR) h2 hk).trans (le_of_eq ?_)
  field_simp

/-- The change for `kr ≤ 1`, for `l ≥ 2`: one more power of `k`. -/
theorem norm_flow_near_le_two (hl2 : 2 ≤ l) {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b)
    (hb : k * b ≤ 1) : ‖flow l k u p b - flow l k u p a‖ ≤ D * nearC l * k ^ 4 * (b - a) := by
  have he : ∫ _ in a..b, D * nearC l * k ^ 4 = D * nearC l * k ^ 4 * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← he]
  refine h.norm_flow_sub_le hk hR ha hab intervalIntegrable_const fun r hr => ?_
  have hrR : R < r := ha.trans_lt hr.1
  have hr0 : 0 < r := hR.trans hrR
  have hkr : k * r ≤ 1 := (mul_le_mul_of_nonneg_left hr.2.le hk.le).trans hb
  have hN := (h.factors_pos hk hR hrR.le).le
  have h1 := h.sq_near hk hR hD hDR hl hg hrR.le hkr
  have h2 : u r ^ 2 ≤ nearC l * (k * r) ^ 6 *
      (sFactor l k u p r ^ 2 + cFactor l k u p r ^ 2) := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (nearC_nonneg l)) hN)
    exact pow_le_pow_of_le_one (by positivity) hkr (by omega)
  refine (weight_le hr0 (hD r hrR) h2 hk).trans (le_of_eq ?_)
  field_simp

include hkR in
/-- The change for `kr ≥ 1`. -/
theorem norm_flow_far_le {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) (hka : 1 ≤ k * a) :
    ‖flow l k u p b - flow l k u p a‖ ≤ D * farC l * k ^ 2 * (1 / a - 1 / b) := by
  have ha0 := hR.trans_le ha
  obtain ⟨hi, he⟩ := integral_inv_sq ha0 hab (D * farC l * k ^ 2)
  rw [← he]
  refine h.norm_flow_sub_le hk hR ha hab hi fun r hr => ?_
  have hrR : R < r := ha.trans_lt hr.1
  have hr0 : 0 < r := hR.trans hrR
  have hkr : 1 ≤ k * r := hka.trans (mul_le_mul_of_nonneg_left hr.1.le hk.le)
  have hN := (h.factors_pos hk hR hrR.le).le
  have h2 := h.sq_far hk hR hkR hD hDR hl hg hrR.le hkr
  refine (weight_le hr0 (hD r hrR) h2 hk).trans (le_of_eq ?_)
  field_simp

omit h hk hDR hl hg in
lemma tail_const_nonneg : 0 ≤ D := by
  have h1 := (abs_nonneg _).trans (hD (R + 1) (by linarith))
  have h2 : 0 < (R + 1) ^ 6 := by positivity
  exact (div_nonneg_iff.1 h1).elim (·.1) fun h => absurd h.2 (not_le.2 h2)

include hkR in
/-- **The change of the amplitude beyond `a`** for `|U| ≤ D/r⁶`, for `l ≥ 1` and any `a ≥ R`. -/
theorem norm_flow_le {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) :
    ‖flow l k u p b - flow l k u p a‖ ≤ D * k ^ 2 * (nearC l / a + farC l * k) := by
  have ha0 := hR.trans_le ha
  have hb0 := ha0.trans_le hab
  have hD0 : 0 ≤ D := tail_const_nonneg hR hD
  have hn := nearC_nonneg l
  have hf := farC_nonneg l
  have near : ∀ b, a ≤ b → k * b ≤ 1 →
      ‖flow l k u p b - flow l k u p a‖ ≤ D * k ^ 2 * (nearC l / a) := fun b hab hb => by
    refine (h.norm_flow_near_le hk hR hD hDR hl hg ha hab hb).trans ?_
    have hb0 := ha0.trans_le hab
    have h1 : 1 / a - 1 / b ≤ 1 / a := by have : 0 < 1 / b := by positivity
                                          linarith
    calc _ ≤ D * nearC l * k ^ 2 * (1 / a) := by gcongr
      _ = _ := by ring
  have far : ∀ c, R ≤ c → c ≤ b → 1 ≤ k * c →
      ‖flow l k u p b - flow l k u p c‖ ≤ D * k ^ 2 * (farC l * k) := fun c hc hcb hkc => by
    refine (h.norm_flow_far_le hk hR hkR hD hDR hl hg hc hcb hkc).trans ?_
    have hc0 := hR.trans_le hc
    have h1 : 1 / c - 1 / b ≤ k := by
      have h2 : 0 < 1 / b := by positivity
      have h3 : 1 / c ≤ k := by rw [div_le_iff₀ hc0]; exact hkc
      linarith
    calc _ ≤ D * farC l * k ^ 2 * k := by gcongr
      _ = _ := by ring
  have h1 : 0 ≤ D * k ^ 2 * (nearC l / a) := by positivity
  have h2 : 0 ≤ D * k ^ 2 * (farC l * k) := by positivity
  rw [mul_add]
  rcases le_total (k * b) 1 with hb | hb
  · linarith [near b hab hb]
  rcases le_total 1 (k * a) with hka | hka
  · linarith [far a ha hab hka]
  have hkk : k * (1 / k) = 1 := by field_simp
  have hak : a ≤ 1 / k := by rw [le_div_iff₀ hk, mul_comm]; exact hka
  have hbk : 1 / k ≤ b := by rw [div_le_iff₀ hk, mul_comm]; exact hb
  have h3 := near (1 / k) hak hkk.le
  have h4 := far (1 / k) (ha.trans hak) hbk hkk.ge
  have h5 := norm_add_le (flow l k u p b - flow l k u p (1 / k))
    (flow l k u p (1 / k) - flow l k u p a)
  rw [sub_add_sub_cancel] at h5
  linarith

include hkR in
/-- **For `l ≥ 2`** the whole tail changes the amplitude by at most a constant times `D k³`. -/
theorem norm_flow_le_two (hl2 : 2 ≤ l) {b : ℝ} (hb : R ≤ b) :
    ‖flow l k u p b - flow l k u p R‖ ≤ D * k ^ 3 * (nearC l + farC l) := by
  have hb0 := hR.trans_le hb
  have hD0 : 0 ≤ D := tail_const_nonneg hR hD
  have hn := nearC_nonneg l
  have hf := farC_nonneg l
  have near : ∀ b, R ≤ b → k * b ≤ 1 →
      ‖flow l k u p b - flow l k u p R‖ ≤ D * k ^ 3 * nearC l := fun b hab hb => by
    refine (h.norm_flow_near_le_two hk hR hD hDR hl hg hl2 le_rfl hab hb).trans ?_
    calc D * nearC l * k ^ 4 * (b - R) = D * nearC l * k ^ 3 * (k * b - k * R) := by ring
      _ ≤ D * nearC l * k ^ 3 * 1 := by
        have : 0 < k * R := by positivity
        gcongr
        linarith
      _ = _ := by ring
  have h2 : 0 ≤ D * k ^ 3 * farC l := by positivity
  rw [mul_add]
  rcases le_total (k * b) 1 with hkb | hkb
  · linarith [near b hb hkb]
  have hkk : k * (1 / k) = 1 := by field_simp
  have hak : R ≤ 1 / k := by rw [le_div_iff₀ hk, mul_comm]; exact hkR
  have hbk : 1 / k ≤ b := by rw [div_le_iff₀ hk, mul_comm]; exact hkb
  have h3 := near (1 / k) hak hkk.le
  have h4 := h.norm_flow_far_le hk hR hkR hD hDR hl hg hak hbk hkk.ge
  have h6 : D * farC l * k ^ 2 * (1 / (1 / k) - 1 / b) ≤ D * k ^ 3 * farC l := by
    have : 0 < 1 / b := by positivity
    calc _ ≤ D * farC l * k ^ 2 * k := by
          rw [one_div_one_div]
          gcongr
          linarith
      _ = _ := by ring
  have h5 := norm_add_le (flow l k u p b - flow l k u p (1 / k))
    (flow l k u p (1 / k) - flow l k u p R)
  rw [sub_add_sub_cancel] at h5
  linarith

end Six

end TailWave

end PhyslibColdAtoms.Scattering
