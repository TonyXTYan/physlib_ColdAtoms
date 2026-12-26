/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HighRising

/-!
# The slopes of all partial amplitudes of large angular momentum

## Overview

A wave of large angular momentum is compared with the free wave up to its turning point (`HighGap`) and by an integral equation
beyond it (`FarSlopes`). Both sides change it, and the two slopes of its amplitude in the wave number, by small powers of
`1/l`. So the amplitudes of all partial waves and their slopes can be added up.

## Key results

* `free_near_turning` : the free waves from just below the turning point on.
* `LongTail.exists_high_slopes` : **`|f_l|`, `|f_l'|` and `|f_l''|` are at most `C/(l+1)²`** from some `l` on, for a range of wave numbers.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Volterra
open scoped Topology Interval
open LongTail (rootL rootL_facts)

/-! ## A. The free waves near the turning point -/

/-- One free wave from just below its turning point on. -/
lemma IsFree.near_turning {l : ℕ} {g g' : ℝ → ℝ} (hg : IsFree l g g') {σ M : ℝ} (h1 : 1 ≤ σ) (hσ : (σ ^ 2) ^ 2 = l * (l + 1))
    (hbig : 2 * M ≤ σ ^ 2) (hbig' : 2 * M ≤ l * (l + 1)) (b0 : ∀ x, σ ^ 2 ≤ x → |g x| ≤ 2 * σ) (b1 : ∀ x, σ ^ 2 ≤ x → |g' x| ≤ 1)
    {x : ℝ} (hx : 0 < x) (hxM : l * (l + 1) - M ≤ x ^ 2) : |g x| ≤ 4 * σ ∧ |g' x| ≤ 4 * σ := by
  rcases le_total (σ ^ 2) x with h2 | h2
  · exact ⟨(b0 x h2).trans (by linarith), (b1 x h2).trans (by linarith)⟩
  set t := σ ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have hd : t - x ≤ 1 / 2 := by
    have h3 : (t - x) * t ≤ M := by nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith
  have pos : ∀ y ∈ Icc x t, 0 < y := fun y hy => hx.trans_le hy.1
  have cg : ContinuousOn g (Icc x t) := fun y hy => (hg.d₁ y (pos y hy)).continuousAt.continuousWithinAt
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h2) cg.abs
  set G := |g y₀| with hG
  have hG0 : 0 ≤ G := abs_nonneg _
  have hle : ∀ y ∈ Icc x t, |g y| ≤ G := fun y hy => hmax hy
  have tm : t ∈ Icc x t := right_mem_Icc.2 h2
  have w1 : ∀ y ∈ Icc x t, |freeCoeff l y| ≤ 1 := fun y hy => by
    have hy0 := pos y hy
    have h3 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hy.1 2
    have h4 : y ^ 2 ≤ l * (l + 1) := by rw [← hσ]; exact pow_le_pow_left₀ hy0.le hy.2 2
    rw [freeCoeff, abs_of_nonneg (by rw [sub_nonneg, one_le_div (by positivity)]; exact h4), sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have s1 : ∀ y ∈ Icc x t, |g' y| ≤ 1 + G / 2 := fun y hy => by
    have h3 := (convex_Icc x t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := fun y => freeCoeff l y * g y) (C := G)
      (fun y hy => (hg.d₂ y (pos y hy)).hasDerivWithinAt) (fun y hy => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc _ ≤ 1 * G := mul_le_mul (w1 y hy) (hle y hy) (abs_nonneg _) zero_le_one
          _ = G := one_mul G) tm hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith [hy.2] : y - t ≤ 0)] at h3
    have h4 := abs_sub_abs_le_abs_sub (g' y) (g' t)
    have h5 := b1 t le_rfl
    have h6 : G * -(y - t) ≤ G * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith [hy.1]) hG0
    linarith
  have s2 : G ≤ 2 * σ + (1 + G / 2) / 2 := by
    have h3 := (convex_Icc x t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := 1 + G / 2)
      (fun y hy => (hg.d₁ y (pos y hy)).hasDerivWithinAt) (fun y hy => s1 y hy) tm hy₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith [hy₀.2] : y₀ - t ≤ 0)] at h3
    have h4 := abs_sub_abs_le_abs_sub (g y₀) (g t)
    have h5 := b0 t le_rfl
    have h6 : (1 + G / 2) * -(y₀ - t) ≤ (1 + G / 2) * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith [hy₀.1]) (by positivity)
    linarith
  have xm : x ∈ Icc x t := left_mem_Icc.2 h2
  exact ⟨(hle x xm).trans (by linarith), (s1 x xm).trans (by linarith)⟩

/-- **Both free waves from just below the turning point on** are at most `4(l(l+1))^{1/4}`, and so are their slopes. -/
lemma free_near_turning {l : ℕ} (hl : 1 ≤ l) {M : ℝ} (hbig : 2 * M ≤ l) {x : ℝ} (hx : 0 < x) (hxM : l * (l + 1) - M ≤ x ^ 2) :
    (|freeS l x| ≤ 4 * rootL l ∧ |freeC l x| ≤ 4 * rootL l ∧ |freeS' l x| ≤ 4 * rootL l ∧ |freeC' l x| ≤ 4 * rootL l) ∧
      |freeCoeff l x| ≤ 1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := rootL_facts hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hs : 0 < rootL l ^ 2 := by positivity
  have sz : ∀ {A B : ℝ}, A ^ 2 + B ^ 2 = 1 → ∀ x, rootL l ^ 2 ≤ x → |freeMix l A B x| ≤ 2 * rootL l ∧ |freeMix' l A B x| ≤ 1 := fun {A B} hAB x hx => by
    have hx0 : 0 < x := hs.trans_le hx
    have h1 := sq_le_turning (A := A) (B := B) hl hs g2 hx0 (Or.inl hx)
    have h2 := abs_slope_le (l := l) (A := A) (B := B) hx0 (by rw [← g2]; exact pow_le_pow_left₀ hs.le hx 2)
    rw [hAB, Real.sqrt_one] at h2
    rw [hAB] at h1
    exact ⟨abs_le_of_sq_le_sq (by nlinarith) (by positivity), h2⟩
  have sS := sz (A := 1) (B := 0) (by norm_num)
  have sC := sz (A := 0) (B := 1) (by norm_num)
  simp only [freeMix, freeMix', one_mul, zero_mul, add_zero, zero_add] at sS sC
  have hb2 : 2 * M ≤ l * (l + 1) := by nlinarith
  obtain ⟨a1, a2⟩ := (isFree_freeS l).near_turning g4 g2 (hbig.trans g3) hb2 (fun x hx => (sS x hx).1) (fun x hx => (sS x hx).2) hx hxM
  obtain ⟨a3, a4⟩ := (isFree_freeC l).near_turning g4 g2 (hbig.trans g3) hb2 (fun x hx => (sC x hx).1) (fun x hx => (sC x hx).2) hx hxM
  refine ⟨⟨a1, a3, a2, a4⟩, ?_⟩
  rw [freeCoeff, abs_le]
  have h1 : (l : ℝ) * (l + 1) / x ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : 0 ≤ (l : ℝ) * (l + 1) / x ^ 2 := by positivity
  constructor <;> linarith

lemma SlopesLe.neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {k₀ b S : ℝ} (hf : SlopesLe f k₀ b S) :
    SlopesLe (fun k => -f k) k₀ b S := by
  have h := hf.clm (-ContinuousLinearMap.id ℝ F) zero_le_one fun x => by rw [one_mul, neg_apply, norm_neg]; rfl
  rw [one_mul] at h
  exact h

/-- A free wave at a fixed distance `b` as a function of the wave number. -/
lemma IsFree.slopes_at {l : ℕ} {g g' : ℝ → ℝ} (hg : IsFree l g g') {b k₀ N S : ℝ} (hb : 0 < b) (hk : 0 < k₀) (hbS : b ≤ S)
    (b0 : |g (k₀ * b)| ≤ N) (b1 : |g' (k₀ * b)| ≤ N) (hw : |freeCoeff l (k₀ * b)| ≤ 1) : SlopesLe (fun k => g (k * b)) k₀ N S := by
  have h0 : ∀ k ∈ Ioi (0 : ℝ), 0 < k * b := fun k hk => mul_pos hk hb
  have hN : 0 ≤ N := (abs_nonneg _).trans b0
  have hlin : ∀ k : ℝ, HasDerivAt (fun k : ℝ => k * b) b k := fun k => by simpa using (hasDerivAt_id' k).mul_const b
  have d1 : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt (fun k => g (k * b)) (g' (k * b) * b) k := fun k hk => (hg.d₁ _ (h0 k hk)).comp k (hlin k)
  have d2 : HasDerivAt (fun k => g' (k * b) * b) (freeCoeff l (k₀ * b) * g (k₀ * b) * b * b) k₀ :=
    ((hg.d₂ _ (h0 k₀ hk)).comp k₀ (hlin k₀)).mul_const b
  have hsm : ContDiffAt ℝ 2 (fun k => g (k * b)) k₀ :=
    ContDiffAt.comp (g := g) (f := fun k : ℝ => k * b) k₀ (hg.contDiffAt (h0 k₀ hk)).1 (contDiffAt_id.mul contDiffAt_const)
  refine SlopesLe.mono_scale (SlopesLe.of_hasDerivAt hsm (by filter_upwards [Ioi_mem_nhds hk] with k hk using d1 k hk) d2 b0 ?_ ?_) hb.le hbS
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb]; gcongr
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hb]
    calc |freeCoeff l (k₀ * b)| * |g (k₀ * b)| * b * b ≤ 1 * N * b * b := by gcongr
      _ = _ := by ring

/-! ## B. The comparison at the turning point -/

namespace LongTail

variable {L : LongTail} {D k₁ k₂ : ℝ}

/-- A distance just below the turning point of the wave `l` at the wave number `k₀`, and what is needed of it. -/
structure TurningAt (L : LongTail) (D k₂ : ℝ) (l : ℕ) (k₀ b S : ℝ) : Prop where
  k_pos : 0 < k₀
  core_lt : L.core < b
  one_le : 1 ≤ b
  le_scale : b ≤ S
  scale_le : S ≤ 2 * b
  near : l * (l + 1) - (L.bound + D + 3) ≤ (k₀ * b) ^ 2
  root_le : rootL l ^ 2 ≤ 3 * k₂ * b
  l_le : l ≤ 3 * k₂ * b

/-- The numbers of `TurningAt`, for all large `l`. -/
lemma exists_turningAt {k₀ B a : ℝ} {l : ℕ} (hk0 : 0 < k₀) (hk₂ : k₀ ≤ k₂) (hB : B = L.bound + D) (hB0 : 0 ≤ B) (ha1 : 1 ≤ a) (hca : L.core < a)
    (hl1 : 1 ≤ l) (hlN' : 2 * (B + 1) + 2 + 4 * a * (2 * k₂ + 1) < l) : ∃ Λ κ b, 0 < κ ∧ k₀ < κ ∧ κ ≤ 2 * k₂ ∧ κ ^ 2 * b ^ 2 < Λ ∧
      b ≤ rootL l ^ 2 / κ ∧ Λ + B = l * (l + 1) ∧ 1 ≤ κ * (Real.sqrt Λ / κ) ∧ a < b ∧ (l : ℝ) * (l + 1) ≤ 8 * k₂ ^ 2 * b ^ 2 ∧ 1 ≤ riseRate Λ κ a ∧
      L.TurningAt D k₂ l k₀ b (Real.sqrt Λ / κ) := by
  have hk2 : 0 < k₂ := hk0.trans_le hk₂
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hak : 0 < a * k₂ := by positivity
  obtain ⟨g1, g2, g3, g4, g5⟩ := rootL_facts hl1
  set lam : ℝ := l * (l + 1) with hlam
  have hlam2 : (l : ℝ) ^ 2 ≤ lam := by rw [hlam]; nlinarith
  have hlaml : (l : ℝ) ≤ lam := by rw [hlam]; nlinarith
  have hlam0 : 0 < lam := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lam - B := ⟨_, rfl⟩
  have hΛhalf : lam / 2 + 1 ≤ Λ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = k₀ * (1 + 1 / lam) := ⟨_, rfl⟩
  have hil : 0 < 1 / lam := by positivity
  have hil1 : 1 / lam ≤ 1 := by rw [div_le_one hlam0]; linarith
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hk0κ : k₀ < κ := by rw [hκ]; nlinarith
  have hκ2 : κ ≤ 2 * k₂ := by
    rw [hκ]
    calc k₀ * (1 + 1 / lam) ≤ k₂ * (1 + 1) := by gcongr
      _ = _ := by ring
  have hΛ1 : 0 < Λ - 1 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (Λ - 1) / κ := ⟨_, rfl⟩
  have hb2 : κ ^ 2 * b ^ 2 = Λ - 1 := by rw [hb, div_pow, Real.sq_sqrt hΛ1.le]; field_simp
  have hbpos : 0 < b := by rw [hb]; exact div_pos (Real.sqrt_pos.2 hΛ1) hκ0
  have hκsq : κ ^ 2 ≤ 4 * k₂ ^ 2 := by
    calc κ ^ 2 ≤ (2 * k₂) ^ 2 := by gcongr
      _ = _ := by ring
  have hblam : lam ≤ 8 * k₂ ^ 2 * b ^ 2 := by
    have t := mul_le_mul_of_nonneg_right hκsq (sq_nonneg b)
    rw [hb2] at t
    linarith
  have h9 : 8 * k₂ ^ 2 * b ^ 2 ≤ (3 * k₂ * b) ^ 2 := by
    have t : 0 ≤ k₂ ^ 2 * b ^ 2 := by positivity
    calc 8 * k₂ ^ 2 * b ^ 2 = 8 * (k₂ ^ 2 * b ^ 2) := by ring
      _ ≤ 9 * (k₂ ^ 2 * b ^ 2) := by linarith
      _ = _ := by ring
  have hbl : (l : ℝ) ≤ 3 * k₂ * b := le_of_sq_le_sq (hlam2.trans (hblam.trans h9)) (by positivity)
  have hab : a < b := by
    have : 3 * k₂ * a < 3 * k₂ * b := by linarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hb1 : 1 ≤ b := ha1.trans hab.le
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt Λ / κ := ⟨_, rfl⟩
  have hbS : b ≤ S := by rw [hb, hS]; gcongr; linarith
  have hS1 : 1 ≤ S := hb1.trans hbS
  have hκS : 1 ≤ κ * S := by
    rw [hS, mul_div_cancel₀ _ hκ0.ne']
    exact Real.one_le_sqrt.2 (by linarith)
  have hS2 : S ≤ 2 * b := by
    rw [hb, hS, ← mul_div_assoc]
    gcongr
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hΛ1.le]
    linarith
  have hbt : b ≤ rootL l ^ 2 / κ := by
    rw [hb]; gcongr
    rw [Real.sqrt_le_left (by positivity), g2]
    linarith
  have hbt0 : b ≤ rootL l ^ 2 / k₀ := hbt.trans (div_le_div_of_nonneg_left (sq_nonneg _) hk0 hk0κ.le)
  have hroot : rootL l ^ 2 ≤ 3 * k₂ * b := le_of_sq_le_sq (by rw [g2]; exact hblam.trans h9) (by positivity)
  have hnear : lam - (B + 3) ≤ (k₀ * b) ^ 2 := by
    have e1 : (k₀ * b) ^ 2 * (1 + 1 / lam) ^ 2 = Λ - 1 := by rw [← hb2, hκ]; ring
    have e2 : (lam - (B + 3)) * (1 + 1 / lam) ^ 2 ≤ Λ - 1 := by
      have h4 : lam * (1 / lam) = 1 := by field_simp
      have h5 : lam * (1 / lam) ^ 2 = 1 / lam := by field_simp
      have h6 : 3 * (2 * (1 / lam) + (1 / lam) ^ 2) ≤ (B + 3) * (2 * (1 / lam) + (1 / lam) ^ 2) := by gcongr; linarith
      have e : (lam - (B + 3)) * (1 + 1 / lam) ^ 2 = lam + 2 * (lam * (1 / lam)) + lam * (1 / lam) ^ 2 - (B + 3) -
          (B + 3) * (2 * (1 / lam) + (1 / lam) ^ 2) := by ring
      rw [e, h4, h5, hΛ]
      have := sq_nonneg (1 / lam)
      linarith
    rw [← e1] at e2
    exact le_of_mul_le_mul_right e2 (by positivity)
  have hbΛ : κ ^ 2 * b ^ 2 < Λ := by rw [hb2]; linarith
  have hga : 1 ≤ riseRate Λ κ a := by
    rw [riseRate, Real.one_le_sqrt, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have h3 : (1 + κ ^ 2) * a ^ 2 ≤ (2 * k₂ + 1) ^ 2 * a ^ 2 := by gcongr; linarith [show (2 * k₂ + 1) ^ 2 = 4 * k₂ ^ 2 + 4 * k₂ + 1 by ring]
    have h4 : (4 * a * (2 * k₂ + 1)) ^ 2 ≤ (l : ℝ) ^ 2 := by gcongr; linarith
    have h5 : (4 * a * (2 * k₂ + 1)) ^ 2 = 16 * ((2 * k₂ + 1) ^ 2 * a ^ 2) := by ring
    have h6 : 0 ≤ (2 * k₂ + 1) ^ 2 * a ^ 2 := by positivity
    linarith
  refine ⟨Λ, κ, b, hκ0, hk0κ, hκ2, hbΛ, hbt, by rw [hΛ]; ring, by rw [← hS]; exact hκS, hab, hblam, hga, ?_⟩
  rw [← hS]
  exact ⟨hk0, hca.trans hab, hb1, hbS, hS2, by rw [← hB]; exact hnear, hroot, hbl⟩

/-- **What the potential does to `u'/u` just below the turning point**, for all large `l` and a range of wave numbers. -/
theorem exists_gap_bound (hD : ∀ r, L.core < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) : ∃ C, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop,
    ∀ k₀ ∈ Icc k₁ k₂, ∃ b S, L.TurningAt D k₂ l k₀ b S ∧ (∀ᶠ k in 𝓝 k₀, L.radial l k b ≠ 0 ∧ freeS l (k * b) ≠ 0) ∧
      SlopesLe (fun k => L.radialSlope l k b / L.radial l k b - k * freeS' l (k * b) / freeS l (k * b)) k₀ (C / b ^ 5) S := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  have hc := L.core_nonneg
  have hb0 := L.boundedBy.nonneg
  set a := L.core + 1 with ha
  have ha1 : 1 ≤ a := by linarith
  have hca0 : L.core < a := by linarith
  have hD0 : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hD (L.core + 1) (by linarith))
    exact (div_nonneg_iff.1 h1).elim (·.1) fun h => absurd h.2 (not_le.2 (by positivity))
  set B := L.bound + D with hB
  have hB0 : 0 ≤ B := by positivity
  set C₁ := 8 + L.bound + 6 * k₂ with hC₁
  refine ⟨320 * C₁ * k₂ ^ 2 * (2 * a) ^ 20 + 10 * (D * 2 ^ 20), by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (B + 1) + 2 + 4 * a * (2 * k₂ + 1))
  filter_upwards [eventually_highWave_le hD (2 * k₂), eventually_highWave_le (L := noPotential) (D := 0) (fun r _ => by simp [noPotential]) (2 * k₂),
    eventually_ge_atTop N, eventually_ge_atTop 1] with l hw hw' hlN hl1 k₀ hk₀
  have hlN' : 2 * (B + 1) + 2 + 4 * a * (2 * k₂ + 1) < l := hN.trans_le (by exact_mod_cast hlN)
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hak : 0 < a * k₂ := by positivity
  have hk0 : 0 < k₀ := hk₁.trans_le hk₀.1
  obtain ⟨Λ, κ, b, hκ0, hk0κ, hκ2, hbΛ, hbt, hΛB, hκS, hab, hblam, hga, hT⟩ := exists_turningAt hk0 hk₀.2 hB hB0 ha1 hca0 hl1 hlN'
  have hb1 := hT.one_le
  have hbS := hT.le_scale
  obtain ⟨g1, g2, g3, g4, g5⟩ := rootL_facts hl1
  have hlam1 : (1 : ℝ) ≤ l * (l + 1) := by nlinarith
  set lam : ℝ := l * (l + 1) with hlam
  have hbpos : 0 < b := zero_lt_one.trans_le hb1
  have hbt0 : b ≤ rootL l ^ 2 / k₀ := hbt.trans (div_le_div_of_nonneg_left (sq_nonneg _) hk0 hk0κ.le)
  set S := Real.sqrt Λ / κ with hS
  have hS1 : 1 ≤ S := hb1.trans hbS
  -- the two families
  have hJ : ∀ k ∈ Ioo (k₀ / 2) κ, 0 < k ∧ k ≤ 2 * k₂ := fun k hk => ⟨by linarith [hk.1], hk.2.le.trans hκ2⟩
  have r1 := L.rising hl1 (k₁ := k₀ / 2) (by positivity) hκ0 (fun k hk => hw k (hJ k hk).1 (hJ k hk).2) hbΛ hbt (by linarith)
  have r2 := noPotential.rising hl1 (k₁ := k₀ / 2) (by positivity) hκ0 (fun k hk => hw' k (hJ k hk).1 (hJ k hk).2) hbΛ hbt
    (by change Λ + (0 + 0) ≤ lam; linarith)
  have hkJ : k₀ ∈ Ioo (k₀ / 2) κ := ⟨by linarith, hk0κ⟩
  have w1 := hw k₀ hk0 (by linarith [hk₀.2])
  have w2 := hw' k₀ hk0 (by linarith [hk₀.2])
  have hca : L.core < a := by linarith
  have hca' : noPotential.core < a := lt_of_lt_of_le one_pos ha1
  -- near the core
  have hat : a ≤ rootL l ^ 2 / (2 * k₀) := by
    rw [le_div_iff₀ (by positivity)]
    calc a * (2 * k₀) ≤ a * (2 * k₂) := by gcongr; exact hk₀.2
      _ ≤ l := by nlinarith
      _ ≤ _ := g3
  have hlow : ∀ s : ℝ, a - 1 / 2 < s → lam / s ^ 2 ≤ 4 * lam := fun s hs => by
    have h3 : (1 : ℝ) / 2 < s := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul h3.le h3.le (by norm_num) (by linarith)]
  obtain ⟨y1, y2⟩ := w1.logSlope_le (a := a) (δ := 1 / 2) (Q := 4 * lam + L.bound) (by norm_num) (by linarith) hat (by positivity) fun s hs _ => by
    have h3 := hlow s hs
    have h4 := (abs_le.1 (L.boundedBy.abs_le s)).2
    have := sq_nonneg k₀
    linarith
  obtain ⟨y3, y4⟩ := w2.logSlope_le (a := a) (δ := 1 / 2) (Q := 4 * lam) (by norm_num) (by change (0 : ℝ) < _; linarith) hat (by positivity) fun s hs _ => by
    have h3 := hlow s hs
    change lam / s ^ 2 + (0 - k₀ ^ 2) ≤ _
    have := sq_nonneg k₀
    linarith
  have hY : |gap (fun k => L.radial l k) (fun k => L.radialSlope l k) (fun k => noPotential.radial l k) (fun k => noPotential.radialSlope l k) k₀ a| ≤
      4 + 4 * lam + L.bound := by
    rw [gap, logSlope, logSlope, abs_le]; constructor <;> linarith
  -- the ratio of the waves
  have hrat : ∀ s ∈ Ioc L.core b, 0 < s → pairRatio (fun k => L.radial l k) (fun k => noPotential.radial l k) k₀ s b ≤ (2 * s / b) ^ 20 := fun s hs hs0 => by
    have h3 := w1.ratio_le_pow hbt0 hs
    have h4 := w2.ratio_le_pow hbt0 (s := s) ⟨hs0, hs.2⟩
    have h5 := r2.ratio_mem hkJ (s := s) hs0 hs.2 le_rfl
    calc _ ≤ (2 * s / b) ^ 10 * (2 * s / b) ^ 10 := mul_le_mul h3 h4 h5.1.le (by positivity)
      _ = _ := by ring
  have hgap := gap_slopes r1 r2 (D := D / a ^ 6) L.boundedBy.meas (fun s hs => (hD s (hca.trans hs)).trans (by gcongr)) hκS hS1 hkJ hca hca' hab.le hY
    (W := fun s => D * 2 ^ 20 / b ^ 20 * s ^ 14) (A := D * 2 ^ 20 / b ^ 5) ((by fun_prop : Continuous fun s : ℝ => D * 2 ^ 20 / b ^ 20 * s ^ 14).intervalIntegrable _ _)
    (fun s hs => by
      have hs0 : 0 < s := (zero_lt_one.trans_le ha1).trans hs.1
      calc _ ≤ D / s ^ 6 * (2 * s / b) ^ 20 := mul_le_mul (hD s (hca.trans hs.1)) (hrat s ⟨hca.trans hs.1, hs.2⟩ hs0)
            (pairRatio_mem r1 r2 hkJ (hca.trans hs.1) (hca'.trans hs.1) hs.2 le_rfl).1.le (by positivity)
        _ = _ := by field_simp) (by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have h3 : 0 ≤ a ^ (14 + 1) := by positivity
      calc _ ≤ D * 2 ^ 20 / b ^ 20 * b ^ 15 := by
            gcongr
            rw [div_le_iff₀ (by positivity)]
            push_cast
            have := pow_pos hbpos 15
            norm_num at h3 ⊢
            linarith
        _ = _ := by field_simp)
  have hra := hrat a ⟨hca, hab.le⟩ (by linarith)
  have hpos : 0 ≤ pairRatio (fun k => L.radial l k) (fun k => noPotential.radial l k) k₀ a b := (pairRatio_mem r1 r2 hkJ hca hca' hab.le le_rfl).1.le
  have hS0 : 0 ≤ S := zero_le_one.trans hS1
  refine ⟨b, S, hT, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds hkJ.1 hkJ.2] with k hk
    have hk' := (hJ k hk).1
    obtain ⟨A, hA⟩ := noPotential_radial hl1 hk'
    have h3 := r2.pos k hk b ⟨hbpos, le_rfl⟩
    simp only [(hA b hbpos).1] at h3
    exact ⟨(r1.pos k hk b ⟨hca.trans hab, le_rfl⟩).ne', right_ne_zero_of_mul h3.ne'⟩
  · refine (hgap.mono hS0 ?_).congr ?_
    · have h3 : 4 + 4 * lam + L.bound + 3 * κ / riseRate Λ κ a ≤ C₁ * (8 * k₂ ^ 2 * b ^ 2) := by
        have h4 : 3 * κ / riseRate Λ κ a ≤ 6 * k₂ := (div_le_self (by positivity) hga).trans (by linarith)
        have h5 : 4 + 4 * lam + L.bound + 6 * k₂ ≤ C₁ * lam := by
          have t1 := mul_le_mul_of_nonneg_left hlam1 hb0
          have t2 := mul_le_mul_of_nonneg_left hlam1 hk₂.le
          rw [hC₁, add_mul, add_mul, mul_assoc]
          linarith
        refine le_trans (by linarith) (h5.trans ?_)
        gcongr
      calc _ ≤ 4 * (C₁ * (8 * k₂ ^ 2 * b ^ 2) * (10 * (2 * a / b) ^ 20)) + 10 * (D * 2 ^ 20 / b ^ 5) := by gcongr
        _ = 320 * C₁ * k₂ ^ 2 * (2 * a) ^ 20 / b ^ 18 + 10 * (D * 2 ^ 20) / b ^ 5 := by field_simp; ring
        _ ≤ 320 * C₁ * k₂ ^ 2 * (2 * a) ^ 20 / b ^ 5 + 10 * (D * 2 ^ 20) / b ^ 5 := by gcongr; norm_num
        _ = _ := by ring
    · filter_upwards [Ioo_mem_nhds hkJ.1 hkJ.2] with k hk
      obtain ⟨A, hA⟩ := noPotential_radial hl1 (hJ k hk).1
      obtain ⟨e1, e2⟩ := hA b hbpos
      have h3 := r2.pos k hk b ⟨hbpos, le_rfl⟩
      simp only [e1] at h3
      have hA0 : A ≠ 0 := left_ne_zero_of_mul h3.ne'
      rw [gap, logSlope, logSlope]
      simp only [e1, e2]
      rw [mul_div_mul_left _ _ hA0]

/-! ## C. Beyond the turning point -/

/-- The value far away is linear in the start. -/
lemma _root_.PhyslibColdAtoms.Scattering.Volterra.farValue_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}
    (m : Kernel E a) (c : ℝ) (x : E) : farValue m (c • x) = c • farValue m x := by
  have e : solution m (c • x) = c • solution m x := by
    rw [solution, solution, ← map_smul]; rfl
  rw [farValue, farValue, e, map_smul, smul_add]

/-- The start of the integral equation beyond the turning point, for the wave that agrees with `ŝ_l` there. `G` is the difference
of the two values of `u'/u`. -/
noncomputable def startPair (l : ℕ) (b : ℝ) (G : ℝ → ℝ) (k : ℝ) : ℝ × ℝ :=
  (1 + k⁻¹ * (G k * (freeS l (k * b) * freeC l (k * b))), -(k⁻¹ * (G k * (freeS l (k * b) * freeS l (k * b)))))

lemma factorPair_eq {l : ℕ} {b k : ℝ} (hb : 0 < b) (hk : 0 < k) (hu : L.radial l k b ≠ 0) (hs : freeS l (k * b) ≠ 0) :
    L.factorPair l k b = (L.radial l k b / freeS l (k * b)) •
      startPair l b (fun k => L.radialSlope l k b / L.radial l k b - k * freeS' l (k * b) / freeS l (k * b)) k := by
  have hw := freeS_mul_freeC'_sub l (mul_pos hk hb).ne'
  refine Prod.ext ?_ ?_
  · change (L.radialSlope l k b * freeC l (k * b) - L.radial l k b * (k * freeC' l (k * b))) / k = L.radial l k b / freeS l (k * b) *
      (1 + k⁻¹ * ((L.radialSlope l k b / L.radial l k b - k * freeS' l (k * b) / freeS l (k * b)) * (freeS l (k * b) * freeC l (k * b))))
    field_simp
    linear_combination (-(L.radial l k b * k)) * hw
  · change -((L.radialSlope l k b * freeS l (k * b) - L.radial l k b * (k * freeS' l (k * b))) / k) = L.radial l k b / freeS l (k * b) *
      -(k⁻¹ * ((L.radialSlope l k b / L.radial l k b - k * freeS' l (k * b) / freeS l (k * b)) * (freeS l (k * b) * freeS l (k * b))))
    field_simp

/-- The value far away minus `(1, 0)`. -/
noncomputable def farChange (L : LongTail) (l : ℕ) (b : ℝ) (G : ℝ → ℝ) (k : ℝ) : ℝ × ℝ :=
  farValue (tailOp L.U l b k) (startPair l b G k) - (1, 0)

lemma startPair_eq (l : ℕ) (b : ℝ) (G : ℝ → ℝ) (k : ℝ) : startPair l b G k = (1, 0) +
    (ContinuousLinearMap.inl ℝ ℝ ℝ (k⁻¹ * (G k * (freeS l (k * b) * freeC l (k * b)))) +
      ContinuousLinearMap.inr ℝ ℝ ℝ (-(k⁻¹ * (G k * (freeS l (k * b) * freeS l (k * b)))))) :=
  Prod.ext (by simp [startPair]) (by simp [startPair])

/-- **The two factors far away**, for the wave that agrees with `ŝ_l` at the turning point: `(1, 0)` up to a small change with small
slopes. -/
lemma farChange_slopes (hD : ∀ r, L.core < r → |L.U r| ≤ D / r ^ 6) (hD0 : 0 ≤ D) {l : ℕ} (hl : 1 ≤ l) {k₀ b S e : ℝ} (hT : L.TurningAt D k₂ l k₀ b S)
    (hbig : 2 * (L.bound + D + 3) + 1 ≤ l) {G : ℝ → ℝ} (hG : SlopesLe G k₀ e S)
    (hη : 2048 * (e * rootL l ^ 2) / k₀ ≤ 1 / 2) (hμ : 1536 * rootL l ^ 2 * D / (k₀ * b ^ 5) ≤ 1 / 2) :
    (∀ᶠ k in 𝓝 k₀, ‖tailOp L.U l b k‖ < 1) ∧ SlopesLe (L.farChange l b G) k₀
      (4096 * (e * rootL l ^ 2) / k₀ + 96 * (1536 * rootL l ^ 2 * D / (k₀ * b ^ 5))) S := by
  have hk := hT.k_pos
  have hb : 0 < b := zero_lt_one.trans_le hT.one_le
  have hS : 0 ≤ S := hb.le.trans hT.le_scale
  have hkb : 0 < k₀ * b := by positivity
  have hB0 := L.boundedBy.nonneg
  have he := hG.nonneg
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨g1, -, -, -, -⟩ := rootL_facts hl
  have hkb1 : 1 ≤ k₀ * b := by
    have h1 := hT.near
    have h2 : (l : ℝ) ≤ l * (l + 1) := by nlinarith
    exact le_of_sq_le_sq (by linarith) hkb.le
  have fr : ∀ x, k₀ * b ≤ x → _ := fun x hx => free_near_turning hl (M := L.bound + D + 3) (by linarith) (hkb.trans_le hx)
    (hT.near.trans (pow_le_pow_left₀ hkb.le hx 2))
  obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := fr _ le_rfl
  have sS := (isFree_freeS l).slopes_at hb hk hT.le_scale a1 a3 a5
  have sC := (isFree_freeC l).slopes_at hb hk hT.le_scale a2 a4 a5
  have sI := slopesLe_inv hk (hkb1.trans (by have := hT.le_scale; gcongr) : 1 ≤ k₀ * S)
  have eη : 4 * (2 / k₀ * (4 * (e * (4 * (4 * rootL l * (4 * rootL l)))))) = 2048 * (e * rootL l ^ 2) / k₀ := by field_simp; ring
  have s1 := sI.mul hS (hG.mul hS (sS.mul hS sC))
  have s2 := (sI.mul hS (hG.mul hS (sS.mul hS sS))).neg
  rw [eη] at s1 s2
  set η := 2048 * (e * rootL l ^ 2) / k₀ with hηd
  have hη0 : 0 ≤ η := s1.nonneg
  -- the start
  have j1 : ∀ x : ℝ, ‖ContinuousLinearMap.inl ℝ ℝ ℝ x‖ ≤ 1 * ‖x‖ := fun x => by simp [Prod.norm_def]
  have j2 : ∀ x : ℝ, ‖ContinuousLinearMap.inr ℝ ℝ ℝ x‖ ≤ 1 * ‖x‖ := fun x => by simp [Prod.norm_def]
  have s3 := (s1.clm (ContinuousLinearMap.inl ℝ ℝ ℝ) zero_le_one j1).add (s2.clm (ContinuousLinearMap.inr ℝ ℝ ℝ) zero_le_one j2)
  have s4 : SlopesLe (startPair l b G) k₀ 2 S := by
    refine (((SlopesLe.const ((1 : ℝ), (0 : ℝ)) k₀ hS).add s3).mono hS ?_).congr (Eventually.of_forall fun k => ?_)
    · have : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [this]; linarith
    · exact startPair_eq l b G k
  -- the kernel
  have s5 := (tailOp_slopes (N₀ := 4 * rootL l) L.boundedBy.meas hb (fun s hs => hD s (hT.core_lt.trans hs)) hk hkb1 (fun x hx => (fr x hx.le).1)
    fun x hx => (fr x hx.le).2).mono_scale hb.le hT.le_scale
  have eμ : 96 * (4 * rootL l) ^ 2 * D / (k₀ * b ^ 5) = 1536 * rootL l ^ 2 * D / (k₀ * b ^ 5) := by ring
  rw [eμ] at s5
  have s6 := farValue_slopes hS s5 hμ s4
  refine ⟨s5.smooth.continuousAt.norm.eventually_lt_const (s5.size.trans_lt (by linarith)),
    ((s3.add s6).mono hS (le_of_eq ?_)).congr (Eventually.of_forall fun k => ?_)⟩
  · rw [hηd]; ring
  · change farValue _ _ - (1, 0) = _
    rw [farValue]
    conv_lhs => rw [startPair_eq l b G k, add_assoc, add_sub_cancel_left]
    rw [← startPair_eq l b G k]

/-- The amplitude from the two factors far away. -/
lemma partialAmplitude_eq_farChange (hD : ∀ r, L.core < r → |L.U r| ≤ D / r ^ 6) {l : ℕ} {b k : ℝ} (hb : 0 < b) (hcb : L.core < b) (hk : 0 < k)
    (hu : L.radial l k b ≠ 0) (hs : freeS l (k * b) ≠ 0) (hm : ‖tailOp L.U l b k‖ < 1) {G : ℝ → ℝ}
    (hG : G = fun k => L.radialSlope l k b / L.radial l k b - k * freeS' l (k * b) / freeS l (k * b)) :
    L.partialAmplitude l k = (((L.farChange l b G k).2 : ℂ) * ((k⁻¹ : ℝ) : ℂ)) *
      (1 + ((L.farChange l b G k).1 - Complex.I * (L.farChange l b G k).2 : ℂ))⁻¹ := by
  have h1 := farValue_eq (R := b) hcb (fun r hr => hD r (hcb.trans hr)) hk l le_rfl hm
  rw [factorPair_eq hb hk hu hs, Volterra.farValue_smul, ← hG] at h1
  have h2 : farValue (tailOp L.U l b k) (startPair l b G k) = (1, 0) + L.farChange l b G k := by rw [farChange, add_sub_cancel]
  rw [h2] at h1
  set y := L.farChange l b G k with hy
  set c := L.radial l k b / freeS l (k * b) with hc
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero hu hs)
  have e1 : L.farSin l k = c * (1 + y.1) := (congrArg Prod.fst h1).symm
  have e2 : L.farCos l k = c * y.2 := by
    have := (congrArg Prod.snd h1).symm
    simpa using this
  rw [partialAmplitude, e1, e2]
  push_cast
  have e3 : (c : ℂ) * (1 + y.1) - Complex.I * (c * y.2) = c * (1 + (y.1 - Complex.I * y.2)) := by ring
  rw [e3, div_eq_mul_inv, mul_inv]
  field_simp

/-- **All partial amplitudes of large angular momentum and their two slopes** are at most `C/(l+1)²`, for a range of wave numbers. -/
theorem exists_high_slopes (hD : ∀ r, L.core < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) : ∃ C, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop,
    ∀ k ∈ Icc k₁ k₂, SlopesLe (L.partialAmplitude l) k (C / ((l : ℝ) + 1) ^ 2) 1 := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  have hc := L.core_nonneg
  have hD0 : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hD (L.core + 1) (by linarith))
    exact (div_nonneg_iff.1 h1).elim (·.1) fun h => absurd h.2 (not_le.2 (by positivity))
  obtain ⟨C, hC, hev⟩ := exists_gap_bound hD hk₁ hk
  set C₂ := (4096 * C + 96 * 1536 * D) * (3 * k₂) / k₁ with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨4 * (2368 * C₂ / k₁) * (6 * k₂) ^ 2, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (L.bound + D + 3) + 1 + 3 * k₂ * (4 * C₂))
  filter_upwards [hev, eventually_ge_atTop N, eventually_ge_atTop 1] with l hl hlN hl1 k₀ hk₀
  obtain ⟨b, S, hT, hne, hG⟩ := hl k₀ hk₀
  have hlN' : 2 * (L.bound + D + 3) + 1 + 3 * k₂ * (4 * C₂) < l := hN.trans_le (by exact_mod_cast hlN)
  have hB0 := L.boundedBy.nonneg
  have hlb : 2 * (L.bound + D + 3) + 1 ≤ l := by
    have : 0 ≤ 3 * k₂ * (4 * C₂) := by positivity
    linarith
  have hk0 := hT.k_pos
  have hb1 := hT.one_le
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hS : 0 ≤ S := hb.le.trans hT.le_scale
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hbC : 4 * C₂ ≤ b := by
    have h1 := hT.l_le
    have h2 : 3 * k₂ * (4 * C₂) ≤ 3 * k₂ * b := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- the size of the change
  have hroot := hT.root_le
  have sm : 4096 * (C / b ^ 5 * rootL l ^ 2) / k₀ + 96 * (1536 * rootL l ^ 2 * D / (k₀ * b ^ 5)) ≤ C₂ / b ^ 4 := by
    calc _ = (4096 * C + 96 * 1536 * D) * rootL l ^ 2 / k₀ / b ^ 5 := by field_simp
      _ ≤ (4096 * C + 96 * 1536 * D) * (3 * k₂ * b) / k₁ / b ^ 5 := by gcongr; exact hk₀.1
      _ = _ := by rw [hC₂]; field_simp
  have hε : C₂ / b ^ 4 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : b ≤ b ^ 4 := le_self_pow₀ hb1 (by norm_num)
    linarith
  have p1 : 0 ≤ 4096 * (C / b ^ 5 * rootL l ^ 2) / k₀ := by positivity
  have p2 : 0 ≤ 96 * (1536 * rootL l ^ 2 * D / (k₀ * b ^ 5)) := by positivity
  have p3 : 4096 * (C / b ^ 5 * rootL l ^ 2) / k₀ = 2 * (2048 * (C / b ^ 5 * rootL l ^ 2) / k₀) := by ring
  obtain ⟨m1, s1⟩ := farChange_slopes hD hD0 hl1 hT hlb hG (by linarith) (by linarith)
  have s2 := s1.mono hS sm
  set ε := C₂ / b ^ 4 with hεd
  have hε0 : 0 ≤ ε := by positivity
  set G : ℝ → ℝ := fun k => L.radialSlope l k b / L.radial l k b - k * freeS' l (k * b) / freeS l (k * b) with hGd
  -- the amplitude
  have oc : ∀ x : ℝ, ‖Complex.ofRealCLM x‖ ≤ 1 * ‖x‖ := fun x => by simp
  have fs : ∀ x : ℝ × ℝ, ‖ContinuousLinearMap.fst ℝ ℝ ℝ x‖ ≤ 1 * ‖x‖ := fun x => by rw [one_mul]; exact norm_fst_le x
  have sn : ∀ x : ℝ × ℝ, ‖ContinuousLinearMap.snd ℝ ℝ ℝ x‖ ≤ 1 * ‖x‖ := fun x => by rw [one_mul]; exact norm_snd_le x
  have c1 := (s2.clm _ zero_le_one fs).clm _ zero_le_one oc
  have c2 := (s2.clm _ zero_le_one sn).clm _ zero_le_one oc
  have c3 := c2.clm (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)) zero_le_one fun x => by simp
  have hkb1 : 1 ≤ k₀ * S := by
    have h1 := hT.near
    have h2 : (l : ℝ) ≤ l * (l + 1) := by nlinarith
    have h3 : 1 ≤ k₀ * b := le_of_sq_le_sq (by linarith) (by positivity)
    exact h3.trans (by have := hT.le_scale; gcongr)
  have ci := (slopesLe_inv hk0 hkb1).clm _ zero_le_one oc
  have den := (SlopesLe.const (1 : ℂ) k₀ hS).add (c1.add c3)
  simp only [one_mul, norm_one] at c1 c2 c3 ci den
  have den2 := den.mono hS (by linarith : 1 + (ε + ε) ≤ 2)
  have hden : 1 / 2 ≤ ‖(1 : ℂ) + (Complex.ofRealCLM (ContinuousLinearMap.fst ℝ ℝ ℝ (L.farChange l b G k₀)) +
      ContinuousLinearMap.mul ℝ ℂ (-Complex.I) (Complex.ofRealCLM (ContinuousLinearMap.snd ℝ ℝ ℝ (L.farChange l b G k₀))))‖ := by
    have h1 := (c1.add c3).size
    have h2 := norm_sub_le_norm_add (1 : ℂ) (Complex.ofRealCLM (ContinuousLinearMap.fst ℝ ℝ ℝ (L.farChange l b G k₀)) +
      ContinuousLinearMap.mul ℝ ℂ (-Complex.I) (Complex.ofRealCLM (ContinuousLinearMap.snd ℝ ℝ ℝ (L.farChange l b G k₀))))
    rw [norm_one] at h2
    linarith
  have fin := (c2.mul hS ci).mul hS (den2.inv hS hden)
  have key : SlopesLe (L.partialAmplitude l) k₀ (2368 * C₂ / k₁ / b ^ 4) S := by
    refine (fin.mono hS ?_).congr ?_
    · calc 4 * (4 * (ε * (2 / k₀)) * (2 + 4 * 2 + 16 * 2 ^ 2)) = 2368 * C₂ / k₀ / b ^ 4 := by rw [hεd]; field_simp; ring
        _ ≤ _ := by gcongr; exact hk₀.1
    · filter_upwards [hne, m1, Ioi_mem_nhds hk0] with k h1 h2 h3
      rw [partialAmplitude_eq_farChange hD hb hT.core_lt h3 h1.1 h1.2 h2 hGd]
      change _ = _ * _ * (1 + (_ + -Complex.I * _))⁻¹
      rw [neg_mul, ← sub_eq_add_neg]
      rfl
  -- the three bounds
  have hK : 0 ≤ 2368 * C₂ / k₁ := by positivity
  have hS2 := hT.scale_le
  have hlb2 : ((l : ℝ) + 1) ^ 2 ≤ (6 * k₂) ^ 2 * b ^ 2 := by
    rw [← mul_pow]
    have := hT.l_le
    gcongr
    linarith
  have t : 2368 * C₂ / k₁ / b ^ 4 * (4 * b ^ 2) ≤ 4 * (2368 * C₂ / k₁) * (6 * k₂) ^ 2 / ((l : ℝ) + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ 2368 * C₂ / k₁ / b ^ 4 * (4 * b ^ 2) * ((6 * k₂) ^ 2 * b ^ 2) := by gcongr
      _ = _ := by field_simp
  have hK4 : 0 ≤ 2368 * C₂ / k₁ / b ^ 4 := by positivity
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  have hS4 : S ^ 2 ≤ 4 * b ^ 2 := by
    calc S ^ 2 ≤ (2 * b) ^ 2 := by gcongr
      _ = _ := by ring
  have hS5 : S ≤ 4 * b ^ 2 := by nlinarith
  refine ⟨key.smooth, key.size.trans (le_trans ?_ t), key.slope.trans ?_, key.slope₂.trans ?_⟩
  · exact le_mul_of_one_le_right hK4 (by linarith)
  · rw [mul_one]; exact (mul_le_mul_of_nonneg_left hS5 hK4).trans t
  · rw [one_pow, mul_one]; exact (mul_le_mul_of_nonneg_left hS4 hK4).trans t

end LongTail

end PhyslibColdAtoms.Scattering
