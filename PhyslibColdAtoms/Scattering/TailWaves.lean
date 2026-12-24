/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AmplitudeFlow
import PhyslibColdAtoms.Scattering.HigherWaves
import PhyslibColdAtoms.Scattering.LongTail

/-!
# The partial waves of a potential with a long tail

## Overview

`LongTail` solves the s-wave for a potential with a tail. Here the same is done for every angular
momentum `l`. The wave `radial l k` is the one of the cut potentials up to the cut. Far away it is
again a free wave, `A ŝ_l(kr) + B ĉ_l(kr)`, and `partialAmplitude l k = (B/k)/(A - iB)`.

## Key results

* `radial_eq_cut` : up to the cut, the waves of the cut potential.
* `tendsto_factors` : for a tail `|U| ≤ D/r⁶` the two factors have limits that do not vanish
  together, and `tendsto_radial_sub` : **far away the wave is the free one** with these factors.
  Nothing else is assumed about the potential.
* `tendsto_cut_partialAmplitude` : the amplitudes of the cut potentials tend to that of the whole
  potential, for every `l`.
* `partialAmplitude_zero` : for `l = 0` it is the amplitude of `LongTail`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval Nat

/-! ## A. The regular solution only sees the potential inside -/

lemma gained_congr {d : ℕ} {W₁ W₂ v₁ v₂ : ℝ → ℝ} {c R r : ℝ} (hr : r ∈ Icc c R)
    (hW : ∀ s ∈ Ioc c R, W₁ s = W₂ s) (hv : ∀ s ∈ Icc c R, v₁ s = v₂ s) :
    gained d W₁ v₁ c r = gained d W₂ v₂ c r := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
  rw [uIoc_of_le hr.1] at hs
  rw [hW s ⟨hs.1, hs.2.trans hr.2⟩, hv s ⟨hs.1.le, hs.2.trans hr.2⟩]

lemma regWave_congr {d : ℕ} {W₁ W₂ f₀ : ℝ → ℝ} {c R : ℝ} (hW : ∀ s ∈ Ioc c R, W₁ s = W₂ s) :
    ∀ r ∈ Icc c R, regWave d W₁ c f₀ r = regWave d W₂ c f₀ r := by
  have h : ∀ n, ∀ r ∈ Icc c R, regTerm d W₁ c f₀ n r = regTerm d W₂ c f₀ n r := fun n => by
    induction n with
    | zero => exact fun r _ => rfl
    | succ n ih =>
      intro r hr
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [uIoc_of_le hr.1] at hs
      rw [gainSlope_of_ge _ _ hs.1.le, gainSlope_of_ge _ _ hs.1.le,
        gained_congr ⟨hs.1.le, hs.2.trans hr.2⟩ hW ih]
  intro r hr
  exact tsum_congr fun n => h n r hr

/-- A function that changes by at most `M/a` beyond `a` has a limit. -/
lemma tendsto_limUnder_of_le {F : ℝ → ℝ} {M a₀ : ℝ}
    (hF : ∀ a b, a₀ ≤ a → a ≤ b → |F b - F a| ≤ M / a) :
    Tendsto F atTop (𝓝 (limUnder atTop F)) := by
  have hlim : Tendsto (fun a => M / a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hc : Cauchy (map F atTop) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
    set c := max N a₀
    refine ⟨F '' Ici c, image_mem_map (Ici_mem_atTop c), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have e1 := hF c x (le_max_right _ _) hx
    have e2 := hF c y (le_max_right _ _) hy
    have e3 := hN c (le_max_left _ _)
    rw [Real.dist_eq]
    have := abs_sub_le (F x) (F c) (F y)
    rw [abs_sub_comm (F c)] at this
    linarith
  exact hc.le_nhds_lim

namespace LongTail

variable (L : LongTail)

lemma regStart_cut {R : ℝ} (hR : L.core ≤ R) (d : ℕ) :
    (L.cut L.core le_rfl).regStart d = (L.cut R hR).regStart d := by
  funext r
  simp only [ShortRange.regStart, cut]
  split_ifs <;> rfl

lemma slopeStart_cut {R : ℝ} (hR : L.core ≤ R) :
    (L.cut L.core le_rfl).slopeStart = (L.cut R hR).slopeStart := by
  simp only [ShortRange.slopeStart, cut]
  split_ifs <;> rfl

/-- The radial part `v = u/r^{l+1}` with `d = 2l + 2`. -/
noncomputable def regular (d : ℕ) (k : ℝ) : ℝ → ℝ :=
  regWave d (L.coeff k) L.core ((L.cut L.core le_rfl).regStart d)

/-- `rᵈ v'(r)`. -/
noncomputable def flux (d : ℕ) (k r : ℝ) : ℝ :=
  (L.cut L.core le_rfl).slopeStart + gained d (L.coeff k) (L.regular d k) L.core r

/-- **The partial wave** `u_l(r)` of the potential with its tail. -/
noncomputable def radial (l : ℕ) (k r : ℝ) : ℝ := r ^ (l + 1) * L.regular (2 * l + 2) k r

/-- Its slope. -/
noncomputable def radialSlope (l : ℕ) (k r : ℝ) : ℝ :=
  (l + 1) * r ^ l * L.regular (2 * l + 2) k r + L.flux (2 * l + 2) k r / r ^ (l + 1)

variable {L} in
/-- **Up to the cut** the partial waves are those of the cut potential. -/
theorem radial_eq_cut {R : ℝ} (hR : L.core ≤ R) (l : ℕ) (k : ℝ) {r : ℝ} (hr : r ∈ Icc L.core R) :
    L.radial l k r = (L.cut R hR).radial l k r ∧
      L.radialSlope l k r = (L.cut R hR).radialSlope l k r := by
  have hW : ∀ s ∈ Ioc L.core R, L.coeff k s = (L.cut R hR).coeff k s := fun s hs => by
    simp [coeff, ShortRange.coeff, cut, hs.2]
  have h1 : ∀ r ∈ Icc L.core R, L.regular (2 * l + 2) k r =
      (L.cut R hR).regular (2 * l + 2) k r := fun r hr => by
    rw [regular, ShortRange.regular, L.regStart_cut hR]
    exact regWave_congr hW r hr
  have h2 : L.flux (2 * l + 2) k r = (L.cut R hR).flux (2 * l + 2) k r := by
    rw [flux, ShortRange.flux, L.slopeStart_cut hR]
    exact congrArg _ (gained_congr hr hW h1)
  exact ⟨by rw [radial, ShortRange.radial, h1 r hr],
    by rw [radialSlope, ShortRange.radialSlope, h1 r hr, h2]⟩

/-- The partial wave beyond any `R > core`, in the form of `AmplitudeFlow`. -/
theorem tailWave (l : ℕ) (k : ℝ) {R : ℝ} (hR : L.core < R) :
    TailWave L.U l k R (L.radial l k) (L.radialSlope l k) := by
  have h0 := L.core_nonneg
  have ev : ∀ {b r : ℝ} (hb : L.core ≤ b), L.core < r → r < b →
      L.radial l k =ᶠ[𝓝 r] (L.cut b hb).radial l k ∧
        L.radialSlope l k =ᶠ[𝓝 r] (L.cut b hb).radialSlope l k := fun hb hr hrb => by
    constructor
    · filter_upwards [Icc_mem_nhds hr hrb] with s hs using (radial_eq_cut hb l k hs).1
    · filter_upwards [Icc_mem_nhds hr hrb] with s hs using (radial_eq_cut hb l k hs).2
  refine ⟨fun r hr => ?_, fun b hb => ?_, ?_, fun r hr => ?_⟩
  · have hrc := hR.trans_le hr
    have hb : L.core ≤ r + 1 := by linarith
    have h1 := (L.cut (r + 1) hb).hasDerivAt_radial l k (h0.trans_lt hrc).ne' hrc.le
    rw [(radial_eq_cut hb l k ⟨hrc.le, by linarith⟩).2]
    exact h1.congr_of_eventuallyEq (ev hb hrc (by linarith)).1
  · have hbc : L.core ≤ b := hR.le.trans hb
    refine ((L.cut b hbc).ac_radialSlope l k ⟨hR, hb⟩).congr fun x hx => ?_
    rw [show (L.cut b hbc).range = b from rfl, uIcc_of_le hb] at hx
    exact (radial_eq_cut hbc l k ⟨hR.le.trans hx.1, hx.2⟩).2.symm
  · have h1 : ∀ n : ℕ, ∀ᵐ r, r ∈ Ioo R (R + n) → HasDerivAt (L.radialSlope l k)
        ((l * (l + 1) / r ^ 2 + (L.U r - k ^ 2)) * L.radial l k r) r := fun n => by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hb : L.core ≤ R + n := by linarith
      filter_upwards [((L.cut (R + n) hb).radialFrom_radial l k).eq] with r hr hrI
      have hrc : L.core < r := hR.trans hrI.1
      have h2 := hr ⟨hrc, hrI.2.le⟩
      have e : (L.cut (R + n) hb).coeff k r = L.U r - k ^ 2 := by
        simp [ShortRange.coeff, cut, hrI.2.le]
      rw [e] at h2
      rw [(radial_eq_cut hb l k ⟨hrc.le, hrI.2.le⟩).1]
      exact h2.congr_of_eventuallyEq (ev hb hrc hrI.2).2
    filter_upwards [ae_all_iff.2 h1] with r hr hRr
    obtain ⟨n, hn⟩ := exists_nat_gt (r - R)
    exact hr n ⟨hRr, by linarith⟩
  · have hrc := hR.trans_le hr
    rw [(radial_eq_cut hrc.le l k ⟨hrc.le, le_rfl⟩).1, (radial_eq_cut hrc.le l k ⟨hrc.le, le_rfl⟩).2]
    exact (L.cut r hrc.le).radial_ne_zero_or l k (h0.trans_lt hrc) hrc.le

/-- The two factors at the distance `r`. -/
noncomputable def sineFactor (l : ℕ) (k : ℝ) : ℝ → ℝ :=
  sFactor l k (L.radial l k) (L.radialSlope l k)

/-- The factor of `ĉ_l`. -/
noncomputable def cosineFactor (l : ℕ) (k : ℝ) : ℝ → ℝ :=
  cFactor l k (L.radial l k) (L.radialSlope l k)

variable {L} in
/-- They are the coefficients of the cut potential. -/
lemma factors_eq_cut {R : ℝ} (hR : L.core ≤ R) (l : ℕ) (k : ℝ) :
    L.sineFactor l k R = (L.cut R hR).waveCos l k ∧
      L.cosineFactor l k R = (L.cut R hR).waveSin l k := by
  obtain ⟨h1, h2⟩ := radial_eq_cut hR l k (r := R) ⟨hR, le_rfl⟩
  constructor
  · rw [sineFactor, sFactor, h1, h2]; rfl
  · rw [cosineFactor, cFactor, h1, h2]; rfl

/-- The amplitude along the tail is the one of the cut potential. -/
lemma flow_eq_cut {R : ℝ} (hR : L.core ≤ R) (l : ℕ) (k : ℝ) :
    flow l k (L.radial l k) (L.radialSlope l k) R = (L.cut R hR).partialAmplitude l k := by
  obtain ⟨h1, h2⟩ := factors_eq_cut hR l k
  rw [ShortRange.partialAmplitude, ← h1, ← h2]; rfl

/-! ## B. Far away -/

/-- The factor of `ŝ_l` far away. -/
noncomputable def farSin (l : ℕ) (k : ℝ) : ℝ := limUnder atTop (L.sineFactor l k)

/-- The factor of `ĉ_l` far away. -/
noncomputable def farCos (l : ℕ) (k : ℝ) : ℝ := limUnder atTop (L.cosineFactor l k)

/-- **The partial amplitude** of the whole potential. -/
noncomputable def partialAmplitude (l : ℕ) (k : ℝ) : ℂ :=
  (L.farCos l k / k : ℝ) / (L.farSin l k - Complex.I * L.farCos l k)

/-- The free waves are bounded far away. -/
lemma exists_free_bound (l : ℕ) : ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x, x₀ ≤ x →
    |freeS l x| ≤ 2 ∧ |freeC l x| ≤ 2 := by
  have h1 := (tendsto_freeS l).eventually (Metric.ball_mem_nhds 0 one_pos)
  have h2 := (tendsto_freeC l).eventually (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max x₀ 1, by positivity, fun x hx => ?_⟩
  obtain ⟨h3, h4⟩ := hx₀ x ((le_max_left _ _).trans hx)
  rw [dist_zero_right, Real.norm_eq_abs] at h3 h4
  have b1 := Real.abs_sin_le_one (x - l * (Real.pi / 2))
  have b2 := Real.abs_cos_le_one (x - l * (Real.pi / 2))
  constructor
  · have := abs_sub_abs_le_abs_sub (freeS l x) (Real.sin (x - l * (Real.pi / 2)))
    linarith
  · have := abs_sub_abs_le_abs_sub (freeC l x) (Real.cos (x - l * (Real.pi / 2)))
    linarith

section Far

variable {L} {D R k : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
include hR hD hk

/-- Beyond the distance `a₀` both factors change little: by at most `16D/(ka)` times their size at
`a`. The distance depends on `k` only through `x₀/k` and `16D/k`. -/
lemma factor_change (l : ℕ) {x₀ a₀ : ℝ} (hb : ∀ x, x₀ ≤ x → |freeS l x| ≤ 2 ∧ |freeC l x| ≤ 2)
    (hRa : R ≤ a₀) (ha1 : 1 ≤ a₀) (hxa : x₀ / k ≤ a₀) (hCa : 2 * (8 * D / k) ≤ a₀) {a b : ℝ}
    (ha : a₀ ≤ a) (hab : a ≤ b) :
    |L.sineFactor l k b - L.sineFactor l k a| + |L.cosineFactor l k b - L.cosineFactor l k a| ≤
      2 * (8 * D / k) / a * (|L.sineFactor l k a| + |L.cosineFactor l k a|) := by
  have hR0 : 0 < R := L.core_nonneg.trans_lt hR
  have hD0 : 0 ≤ D := TailWave.tail_const_nonneg hR0 hD
  set C := 8 * D / k with hC
  have hC0 : 0 ≤ C := by positivity
  have h := L.tailWave l k hR
  have ha0 : 0 < a := by linarith
  set A := L.sineFactor l k with hA
  set B := L.cosineFactor l k with hB
  set g : ℝ → ℝ := fun r => |A r| + |B r| with hg
  -- both changes against the largest size on the way
  have step : ∀ x, a ≤ x → ∀ M, (∀ r ∈ Icc a x, g r ≤ M) →
      |A x - A a| + |B x - B a| ≤ C / a * M := by
    intro x hax M hM
    obtain ⟨⟨aA, aB⟩, hd⟩ := h.factors_deriv hk hR0 (hRa.trans ha) hax
    have hM0 : 0 ≤ M := by
      refine le_trans ?_ (hM a (left_mem_Icc.2 hax)); positivity
    obtain ⟨hi, he⟩ := TailWave.integral_inv_sq ha0 hax (C / 2 * M)
    have one : ∀ {F F' : ℝ → ℝ}, AbsolutelyContinuousOnInterval F a x →
        (∀ᵐ r, r ∈ Ioo a x → HasDerivAt F (F' r) r) →
        (∀ r ∈ Ioo a x, |F' r| ≤ C / 2 * M / r ^ 2) → |F x - F a| ≤ C / 2 / a * M := by
      intro F F' aF hF hle
      rw [← aF.integral_deriv_eq_sub, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun r => C / 2 * M / r ^ 2) hax ?_
        hi).trans ?_
      · have ne2 : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
        filter_upwards [hF, ne2] with r hr n2 hrI
        have hro : r ∈ Ioo a x := ⟨hrI.1, hrI.2.lt_of_ne n2⟩
        rw [(hr hro).deriv]
        exact hle r hro
      · rw [he]
        have : 0 < 1 / x := by have := ha0.trans_le hax; positivity
        calc _ ≤ C / 2 * M * (1 / a) := by gcongr; linarith
          _ = _ := by ring
    have bnd : ∀ r ∈ Ioo a x, ∀ z, |z| ≤ 2 →
        |L.U r * L.radial l k r * z / k| ≤ C / 2 * M / r ^ 2 := by
      intro r hr z hz
      have hr0 : 0 < r := ha0.trans hr.1
      have hrR : R < r := (hRa.trans ha).trans_lt hr.1
      have hkr : x₀ ≤ k * r := by
        have : x₀ / k ≤ r := (hxa.trans ha).trans hr.1.le
        rwa [div_le_iff₀ hk, mul_comm] at this
      obtain ⟨b1, b2⟩ := hb _ hkr
      have hu : |L.radial l k r| ≤ 2 * M := by
        have e := (eq_freeMix l hk.ne' hr0.ne' (L.radial l k) (L.radialSlope l k)).1
        have e' : L.radial l k r = A r * freeS l (k * r) + B r * freeC l (k * r) := e
        rw [e']
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := hM r ⟨hr.1.le, hr.2.le⟩
        simp only [hg] at h1
        nlinarith [mul_le_mul_of_nonneg_left b1 (abs_nonneg (A r)),
          mul_le_mul_of_nonneg_left b2 (abs_nonneg (B r))]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hk]
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have h2 : |L.U r| * |L.radial l k r| * |z| ≤ D / r ^ 6 * (2 * M) * 2 :=
        mul_le_mul (mul_le_mul (hD r hrR) hu (abs_nonneg _) (by positivity)) hz (abs_nonneg _)
          (by positivity)
      have h3 : D / r ^ 6 ≤ D / r ^ 2 :=
        div_le_div_of_nonneg_left hD0 (by positivity) (pow_le_pow_right₀ hr1 (by norm_num))
      calc _ ≤ D / r ^ 6 * (2 * M) * 2 / k := by gcongr
        _ ≤ D / r ^ 2 * (2 * M) * 2 / k := by gcongr
        _ = _ := by rw [hC]; field_simp; ring
    have hkr : ∀ r ∈ Ioo a x, x₀ ≤ k * r := fun r hr => by
      have : x₀ / k ≤ r := (hxa.trans ha).trans hr.1.le
      rwa [div_le_iff₀ hk, mul_comm] at this
    have h1 := one aA (hd.mono fun r hr hrI => (hr hrI).1)
      fun r hr => bnd r hr _ (hb _ (hkr r hr)).2
    have h2 := one aB (hd.mono fun r hr hrI => (hr hrI).2) fun r hr => by
      rw [abs_neg]; exact bnd r hr _ (hb _ (hkr r hr)).1
    have h1 : |A x - A a| ≤ C / 2 / a * M := h1
    have h2 : |B x - B a| ≤ C / 2 / a * M := h2
    calc _ ≤ C / 2 / a * M + C / 2 / a * M := add_le_add h1 h2
      _ = _ := by ring
  -- the largest size is at most twice the first one
  have cg : ContinuousOn g (Icc a b) := by
    obtain ⟨⟨aA, aB⟩, -⟩ := h.factors_deriv hk hR0 (hRa.trans ha) hab
    have h1 := aA.continuousOn
    have h2 := aB.continuousOn
    rw [uIcc_of_le hab] at h1 h2
    exact h1.abs.add h2.abs
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) cg
  have h1 := step x hx.1 (g x) fun r hr => hmax ⟨hr.1, hr.2.trans hx.2⟩
  have hgx : 0 ≤ g x := by simp only [hg]; positivity
  have h3 : C / a ≤ 1 / 2 := by rw [div_le_iff₀ ha0]; linarith
  have h4 : g x ≤ 2 * g a := by
    have h5 := abs_sub_abs_le_abs_sub (A x) (A a)
    have h6 := abs_sub_abs_le_abs_sub (B x) (B a)
    have h7 := mul_le_mul_of_nonneg_right h3 hgx
    simp only [hg] at h1 h7 ⊢
    linarith
  refine (step b hab (2 * g a) fun r hr => (hmax hr).trans h4).trans (le_of_eq ?_)
  ring

/-- Beyond some distance both factors change little: by at most `K/a` times their size at `a`. -/
lemma exists_factor_change (l : ℕ) : ∃ a₀ K, R ≤ a₀ ∧ 0 < a₀ ∧ 0 ≤ K ∧ ∀ a b, a₀ ≤ a → a ≤ b →
    |L.sineFactor l k b - L.sineFactor l k a| + |L.cosineFactor l k b - L.cosineFactor l k a| ≤
      K / a * (|L.sineFactor l k a| + |L.cosineFactor l k a|) := by
  have hD0 : 0 ≤ D := TailWave.tail_const_nonneg (L.core_nonneg.trans_lt hR) hD
  obtain ⟨x₀, -, hb⟩ := exists_free_bound l
  have ha1 : 1 ≤ max (max R 1) (max (x₀ / k) (2 * (8 * D / k))) :=
    (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨max (max R 1) (max (x₀ / k) (2 * (8 * D / k))), 2 * (8 * D / k),
    (le_max_left _ _).trans (le_max_left _ _), by linarith, by positivity, fun a b ha hab =>
      factor_change hR hD hk l hb ((le_max_left _ _).trans (le_max_left _ _)) ha1
        ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) ha hab⟩

/-- **The two factors have limits**, and these do not vanish together. -/
theorem tendsto_factors (l : ℕ) : Tendsto (L.sineFactor l k) atTop (𝓝 (L.farSin l k)) ∧
    Tendsto (L.cosineFactor l k) atTop (𝓝 (L.farCos l k)) ∧
      (L.farSin l k ≠ 0 ∨ L.farCos l k ≠ 0) := by
  obtain ⟨a₀, K, hRa, ha0, hK, h⟩ := exists_factor_change hR hD hk l
  set A := L.sineFactor l k with hA
  set B := L.cosineFactor l k with hB
  have hR0 : 0 < R := L.core_nonneg.trans_lt hR
  set G := |A a₀| + |B a₀| with hG
  have hG0 : 0 ≤ G := by positivity
  -- one bound for all distances
  have hbd : ∀ a, a₀ ≤ a → |A a| + |B a| ≤ (K / a₀ + 1) * G := fun a ha => by
    have h1 := h a₀ a le_rfl ha
    have h2 := abs_sub_abs_le_abs_sub (A a) (A a₀)
    have h3 := abs_sub_abs_le_abs_sub (B a) (B a₀)
    have h1 : |A a - A a₀| + |B a - B a₀| ≤ K / a₀ * G := h1
    rw [add_mul, one_mul, hG]
    rw [hG] at h1
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = K * ((K / a₀ + 1) * G) := ⟨_, rfl⟩
  have hch : ∀ a b, a₀ ≤ a → a ≤ b → |A b - A a| + |B b - B a| ≤ M / a := fun a b ha hab => by
    refine (h a b ha hab).trans ?_
    have := hbd a ha
    have ha' := ha0.trans_le ha
    calc K / a * (|A a| + |B a|) ≤ K / a * ((K / a₀ + 1) * G) := by gcongr
      _ = _ := by rw [hM]; ring
  clear hM
  have tA := tendsto_limUnder_of_le (F := A) fun a b ha hab =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hch a b ha hab)
  have tB := tendsto_limUnder_of_le (F := B) fun a b ha hab =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hch a b ha hab)
  refine ⟨tA, tB, ?_⟩
  -- the limit keeps at least half of the size
  obtain ⟨a, ha, h2K⟩ : ∃ a, a₀ ≤ a ∧ 2 * K ≤ a := ⟨max a₀ (2 * K), le_max_left _ _, le_max_right _ _⟩
  have ha' : 0 < a := ha0.trans_le ha
  have hpos : 0 < |A a| + |B a| := by
    have h1 := (L.tailWave l k hR).factors_pos hk hR0 (hRa.trans ha)
    by_contra hcon
    have h2 : |A a| = 0 := by linarith [abs_nonneg (A a), abs_nonneg (B a)]
    have h3 : |B a| = 0 := by linarith [abs_nonneg (A a), abs_nonneg (B a)]
    have h1 : 0 < A a ^ 2 + B a ^ 2 := h1
    rw [abs_eq_zero.1 h2, abs_eq_zero.1 h3] at h1
    simp at h1
  have hKa : K / a ≤ 1 / 2 := (div_le_iff₀ ha').2 (by linarith)
  have hge : (|A a| + |B a|) / 2 ≤ |L.farSin l k| + |L.farCos l k| := by
    refine ge_of_tendsto (tA.abs.add tB.abs) ?_
    filter_upwards [eventually_ge_atTop a] with b hab
    have h1 := h a b ha hab
    have h2 := abs_sub_abs_le_abs_sub (A a) (A b)
    have h3 := abs_sub_abs_le_abs_sub (B a) (B b)
    rw [abs_sub_comm] at h2 h3
    have h4 := h1.trans (mul_le_mul_of_nonneg_right hKa hpos.le)
    clear hKa
    linarith
  clear hKa
  by_contra hcon
  push Not at hcon
  rw [hcon.1, hcon.2] at hge
  simp at hge
  linarith

/-- **Far away the wave is the free one**, `A ŝ_l(kr) + B ĉ_l(kr)`, for every `l`. -/
theorem tendsto_radial_sub (l : ℕ) : Tendsto (fun r => L.radial l k r -
    (L.farSin l k * freeS l (k * r) + L.farCos l k * freeC l (k * r))) atTop (𝓝 0) := by
  obtain ⟨tA, tB, -⟩ := tendsto_factors hR hD hk l
  obtain ⟨x₀, hx₀, hb⟩ := exists_free_bound l
  have h1 := (((tA.sub_const (L.farSin l k)).abs).const_mul 2).add
    (((tB.sub_const (L.farCos l k)).abs).const_mul 2)
  simp only [sub_self, abs_zero, mul_zero, add_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (x₀ / k)] with r hr
  have hr0 : 0 < r := (div_pos hx₀ hk).trans_le hr
  have hkr : x₀ ≤ k * r := by rwa [div_le_iff₀ hk, mul_comm] at hr
  obtain ⟨b1, b2⟩ := hb _ hkr
  have e : L.radial l k r = L.sineFactor l k r * freeS l (k * r) +
    L.cosineFactor l k r * freeC l (k * r) :=
      (eq_freeMix l hk.ne' hr0.ne' (L.radial l k) (L.radialSlope l k)).1
  have e2 : L.radial l k r - (L.farSin l k * freeS l (k * r) + L.farCos l k * freeC l (k * r)) =
      (L.sineFactor l k r - L.farSin l k) * freeS l (k * r) +
        (L.cosineFactor l k r - L.farCos l k) * freeC l (k * r) := by rw [e]; ring
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_comm 2, mul_comm 2]
  gcongr

/-- **Cutting the tail off is allowed in every partial wave**: the amplitudes of the cut potentials
tend to the one of the whole potential. -/
theorem tendsto_flow (l : ℕ) :
    Tendsto (flow l k (L.radial l k) (L.radialSlope l k)) atTop (𝓝 (L.partialAmplitude l k)) := by
  obtain ⟨tA, tB, hne⟩ := tendsto_factors hR hD hk l
  have hden : (L.farSin l k - Complex.I * L.farCos l k : ℂ) ≠ 0 := fun h0 => by
    have e1 := congrArg Complex.re h0
    have e2 := congrArg Complex.im h0
    simp at e1 e2
    exact hne.elim (· e1) (· e2)
  have c : ∀ {F : ℝ → ℝ} {x : ℝ}, Tendsto F atTop (𝓝 x) →
      Tendsto (fun r => (F r : ℂ)) atTop (𝓝 (x : ℂ)) := fun h =>
    (Complex.continuous_ofReal.tendsto _).comp h
  exact (c (tB.div_const k)).div ((c tA).sub ((c tB).const_mul Complex.I)) hden

/-- For `l = 0` this is the amplitude of `LongTail`. -/
theorem partialAmplitude_zero : L.partialAmplitude 0 k = L.amplitude k := by
  refine tendsto_nhds_unique (tendsto_flow hR hD hk 0) ?_
  have hR0 : 0 < R := L.core_nonneg.trans_lt hR
  have c : ∀ {F : ℝ → ℝ} {x : ℝ}, Tendsto F atTop (𝓝 x) →
      Tendsto (fun r => (F r : ℂ)) atTop (𝓝 (x : ℂ)) := fun h =>
    (Complex.continuous_ofReal.tendsto _).comp h
  have h1 : Tendsto (fun r => (L.cosFactor k r : ℂ) /
      (L.sinFactor k r - Complex.I * (k * L.cosFactor k r))) atTop (𝓝 (L.amplitude k)) :=
    (c (L.tendsto_cosFactor k)).div ((c (L.tendsto_sinFactor k)).sub
      (((c (L.tendsto_cosFactor k)).const_mul (k : ℂ)).const_mul Complex.I)) (L.jost_ne_zero hk.ne')
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop R] with r hr
  have hrc : L.core ≤ r := hR.le.trans hr
  rw [L.flow_eq_cut hrc, (L.cut r hrc).partialAmplitude_zero hk.ne' (hR0.trans_le hr),
    ShortRange.amplitude, ShortRange.jost]
  obtain ⟨e1, e2⟩ := L.u_eq_cut hrc k (r := r) ⟨hrc, le_rfl⟩
  have e3 : (L.cut r hrc).sinPart k = k * L.cosFactor k r := by
    rw [ShortRange.sinPart, cosFactor, e1, e2, mul_sub, ← mul_assoc, mul_left_comm k, mul_sinOver]
    rfl
  have e4 : (L.cut r hrc).cosPart k = L.sinFactor k r := by
    rw [ShortRange.cosPart, sinFactor, e1, e2]
    change k * (L.cut r hrc).u k r * Real.sin (k * r) + (L.cut r hrc).p k r * Real.cos (k * r) = _
    ring
  rw [e3, e4, mul_div_cancel_left₀ _ hk.ne']
  push_cast
  ring

end Far

end LongTail

end PhyslibColdAtoms.Scattering
