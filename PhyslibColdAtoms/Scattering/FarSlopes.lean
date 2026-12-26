/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EnergySlopes
import PhyslibColdAtoms.Scattering.TailKernel
import PhyslibColdAtoms.Scattering.VolterraSlopes

/-!
# The partial waves far away as smooth functions of the energy

## Overview

Along the tail the two factors `A` and `B` of a partial wave obey a linear integral equation (`VolterraSlopes`) with the kernel
`U(r)/k` times products of the free waves at `kr` (`TailKernel`), and they start from the wave at a fixed distance
(`EnergySlopes`). So their limits far away, and with them the amplitude of each partial wave, have two slopes in the wave number.

## Key results

* `LongTail.tailOp` : the kernel; `LongTail.tailOp_slopes` : the bounds of its slopes.
* `LongTail.farValue_eq` : the limits of the two factors as the value far away of the integral equation.
* `LongTail.contDiffAt_partialAmplitude` : **`f_l(k)` has two continuous slopes** for `k > 0`.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Volterra
open scoped Topology Interval BoundedContinuousFunction

/-! ## A. Products of free waves -/

/-- The factor of the equation `g'' = (l(l+1)/x² - 1) g` of the free waves. -/
noncomputable def freeCoeff (l : ℕ) (x : ℝ) : ℝ := l * (l + 1) / x ^ 2 - 1

/-- A solution of the equation of the free waves, with its slope. -/
structure IsFree (l : ℕ) (g g' : ℝ → ℝ) : Prop where
  d₁ : ∀ x, 0 < x → HasDerivAt g (g' x) x
  d₂ : ∀ x, 0 < x → HasDerivAt g' (freeCoeff l x * g x) x

lemma isFree_freeS (l : ℕ) : IsFree l (freeS l) (freeS' l) := ⟨fun _ hx => hasDerivAt_freeS l hx.ne', fun _ hx => hasDerivAt_freeS' l hx.ne'⟩

lemma isFree_freeC (l : ℕ) : IsFree l (freeC l) (freeC' l) := ⟨fun _ hx => hasDerivAt_freeC l hx.ne', fun _ hx => hasDerivAt_freeC' l hx.ne'⟩

lemma hasDerivAt_freeCoeff (l : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (freeCoeff l) (-(2 * (l * (l + 1)) / x ^ 3)) x := by
  have h1 := (((hasDerivAt_pow 2 x).inv (by positivity)).const_mul ((l : ℝ) * (l + 1))).sub_const 1
  have e : freeCoeff l = fun x => (l : ℝ) * (l + 1) * (x ^ 2)⁻¹ - 1 := funext fun x => by rw [freeCoeff, div_eq_mul_inv]
  rw [e]
  refine h1.congr_deriv ?_
  field_simp
  norm_num
  ring

namespace IsFree

variable {l : ℕ} {g g' h h' : ℝ → ℝ} (hg : IsFree l g g') (hh : IsFree l h h') {x : ℝ} (hx : 0 < x)
include hg hh hx

lemma prod₁ : HasDerivAt (fun x => g x * h x) (g' x * h x + g x * h' x) x := (hg.d₁ x hx).mul (hh.d₁ x hx)

lemma prod₂ : HasDerivAt (fun x => g' x * h x + g x * h' x) (2 * freeCoeff l x * (g x * h x) + 2 * (g' x * h' x)) x := by
  convert ((hg.d₂ x hx).mul (hh.d₁ x hx)).add ((hg.d₁ x hx).mul (hh.d₂ x hx)) using 1
  ring

lemma prod₃ : HasDerivAt (fun x => 2 * freeCoeff l x * (g x * h x) + 2 * (g' x * h' x))
    (2 * -(2 * (l * (l + 1)) / x ^ 3) * (g x * h x) + 4 * freeCoeff l x * (g' x * h x + g x * h' x)) x := by
  convert (((hasDerivAt_freeCoeff l hx).const_mul 2).mul (hg.prod₁ hh hx)).add (((hg.d₂ x hx).mul (hh.d₂ x hx)).const_mul 2) using 1
  ring

omit hh in
lemma contDiffAt : ContDiffAt ℝ 2 g x ∧ ContDiffAt ℝ 2 g' x := by
  have cw : ContinuousOn (freeCoeff l) (Ioi 0) := fun y hy => (hasDerivAt_freeCoeff l hy).continuousAt.continuousWithinAt
  have c1 : ContinuousOn g (Ioi 0) := fun y hy => (hg.d₁ y hy).continuousAt.continuousWithinAt
  have c2 : ContinuousOn g' (Ioi 0) := fun y hy => (hg.d₂ y hy).continuousAt.continuousWithinAt
  have c3 : ContinuousOn (fun x : ℝ => -(2 * ((l : ℝ) * (l + 1)) / x ^ 3)) (Ioi 0) :=
    (continuousOn_const.div (by fun_prop) fun y hy => (pow_pos (mem_Ioi.1 hy) 3).ne').neg
  have hx' : x ∈ Ioi (0 : ℝ) := hx
  exact ⟨contDiffAt_two isOpen_Ioi hx' hg.d₁ hg.d₂ (cw.mul c1),
    contDiffAt_two isOpen_Ioi hx' hg.d₂ (fun y hy => (hasDerivAt_freeCoeff l hy).mul (hg.d₁ y hy)) ((c3.mul c1).add (cw.mul c2))⟩

end IsFree

/-- One bound for both free waves and their slopes beyond a distance. -/
def FreeBound (l : ℕ) (x₀ N : ℝ) : Prop := ∀ x, x₀ < x → |freeS l x| ≤ N ∧ |freeC l x| ≤ N ∧ |freeS' l x| ≤ N ∧ |freeC' l x| ≤ N

lemma exists_freeBound (l : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) : ∃ N, 0 ≤ N ∧ FreeBound l x₀ N := by
  have one : ∀ {f : ℝ → ℝ} {g : ℝ → ℝ} , (∀ x, 0 < x → ContinuousAt f x) → Tendsto (fun x => f x - g x) atTop (𝓝 0) → (∀ x, |g x| ≤ 1) →
      ∃ N, 0 ≤ N ∧ ∀ x, x₀ < x → |f x| ≤ N := fun {f g} hf ht hg => by
    obtain ⟨X, hX⟩ := eventually_atTop.1 (ht.eventually (Metric.ball_mem_nhds 0 one_pos))
    obtain ⟨N, hN⟩ := (isCompact_Icc (a := x₀) (b := X)).exists_bound_of_continuousOn (f := f) fun x hx =>
      (hf x (hx₀.trans_le hx.1)).continuousWithinAt
    refine ⟨max N 2, by positivity, fun x hx => ?_⟩
    rcases le_total x X with h1 | h1
    · exact (hN x ⟨hx.le, h1⟩).trans (le_max_left _ _)
    · have h2 := hX x h1
      rw [Real.dist_eq, sub_zero] at h2
      have h3 := abs_add_le (f x - g x) (g x)
      rw [sub_add_cancel] at h3
      exact (h3.trans (by linarith [hg x])).trans (le_max_right _ _)
  obtain ⟨N₁, n1, b1⟩ := one (fun x hx => (hasDerivAt_freeS l hx.ne').continuousAt) (tendsto_freeS l) fun x => Real.abs_sin_le_one _
  obtain ⟨N₂, n2, b2⟩ := one (fun x hx => (hasDerivAt_freeC l hx.ne').continuousAt) (tendsto_freeC l) fun x => Real.abs_cos_le_one _
  obtain ⟨N₃, n3, b3⟩ := one (fun x hx => (hasDerivAt_freeS' l hx.ne').continuousAt) (tendsto_freeS' l) fun x => Real.abs_cos_le_one _
  obtain ⟨N₄, n4, b4⟩ := one (g := fun x => -Real.sin (x - l * (Real.pi / 2))) (fun x hx => (hasDerivAt_freeC' l hx.ne').continuousAt)
    ((tendsto_freeC' l).congr fun x => by ring) fun x => by rw [abs_neg]; exact Real.abs_sin_le_one _
  exact ⟨N₁ + N₂ + N₃ + N₄, by positivity, fun x hx => ⟨(b1 x hx).trans (by linarith), (b2 x hx).trans (by linarith),
    (b3 x hx).trans (by linarith), (b4 x hx).trans (by linarith)⟩⟩

/-- **The potential times a product of two free waves** as a smooth function of the wave number. -/
lemma IsFree.kernel_slopes {l : ℕ} {g g' h h' : ℝ → ℝ} (hg : IsFree l g g') (hh : IsFree l h h') {U : ℝ → ℝ} {a D k₀ : ℝ}
    (hU : Measurable U) (ha : 0 < a) (hD : ∀ s, a < s → |U s| ≤ D / s ^ 6) (hk : 0 < k₀) {N N₀ : ℝ}
    (bg : ∀ x, k₀ * a / 2 < x → |g x| ≤ N ∧ |g' x| ≤ N) (bh : ∀ x, k₀ * a / 2 < x → |h x| ≤ N ∧ |h' x| ≤ N)
    (cg : ∀ x, k₀ * a < x → |g x| ≤ N₀ ∧ |g' x| ≤ N₀) (ch : ∀ x, k₀ * a < x → |h x| ≤ N₀ ∧ |h' x| ≤ N₀)
    (hl : ∀ x, k₀ * a < x → |freeCoeff l x| ≤ 1) :
    SlopesLe (fun k => kern a (piece U 0 (fun x => g x * h x) k)) k₀ (4 * N₀ ^ 2 * D / a ^ 5) a := by
  have hka : 0 < k₀ * a := by positivity
  set x₀ := k₀ * a / 2 with hx₀
  have h0 : 0 < x₀ := by positivity
  have hlt : x₀ < k₀ * a := by rw [hx₀]; linarith
  set Λ : ℝ := l * (l + 1) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have pr : ∀ {u v p q : ℝ}, |u| ≤ p → |v| ≤ q → |u * v| ≤ p * q := fun hu hv => by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  have w1 : ∀ x, x₀ < x → |freeCoeff l x| ≤ Λ / x₀ ^ 2 + 1 := fun x hx => by
    have hx0 := h0.trans hx
    have h1 : Λ / x ^ 2 ≤ Λ / x₀ ^ 2 := by gcongr
    have h2 : 0 ≤ Λ / x ^ 2 := by positivity
    rw [freeCoeff, abs_le]; constructor <;> linarith
  have w2 : ∀ x, x₀ < x → |-(2 * Λ / x ^ 3)| ≤ 2 * Λ / x₀ ^ 3 := fun x hx => by
    have hx0 := h0.trans hx
    rw [abs_neg, abs_of_nonneg (by positivity)]
    gcongr
  have N0 : 0 ≤ N := (abs_nonneg _).trans (bg (k₀ * a) hlt).1
  have NN : 0 ≤ N * N := by positivity
  have e0 : 0 ≤ Λ / x₀ ^ 2 := by positivity
  have e1 : 0 ≤ Λ / x₀ ^ 3 := by positivity
  have fin : ∀ x, x₀ < x → ∀ {n w : ℝ}, 0 ≤ w → (|g x| ≤ n ∧ |g' x| ≤ n) → (|h x| ≤ n ∧ |h' x| ≤ n) → |freeCoeff l x| ≤ w →
      |g x * h x| ≤ n * n ∧ |g' x * h x + g x * h' x| ≤ 2 * (n * n) ∧
      |2 * freeCoeff l x * (g x * h x) + 2 * (g' x * h' x)| ≤ (2 * w + 2) * (n * n) := fun x hx {n w} hw a1 a2 a3 => by
    refine ⟨pr a1.1 a2.1, (abs_add_le _ _).trans ?_, (abs_add_le _ _).trans ?_⟩
    · linarith [pr a1.2 a2.1, pr a1.1 a2.2]
    · have t1 := pr a3 (pr a1.1 a2.1)
      have t2 := pr a1.2 a2.2
      rw [mul_assoc, abs_mul 2, abs_mul 2, abs_two]
      linarith
  have big : 0 ≤ 4 * (Λ / x₀ ^ 3) * (N * N) + 8 * (Λ / x₀ ^ 2 + 1) * (N * N) + 2 * (N * N) := by positivity
  refine PhyslibColdAtoms.Scattering.kernel_slopes hU ha hD (fun x hx => hg.prod₁ hh hx) (fun x hx => hg.prod₂ hh hx)
    (fun x hx => hg.prod₃ hh hx) h0 hlt (Q := 4 * (Λ / x₀ ^ 3) * (N * N) + 8 * (Λ / x₀ ^ 2 + 1) * (N * N) + 2 * (N * N)) ?_ ?_
  · intro x hx
    obtain ⟨f1, f2, f3⟩ := fin x hx (by positivity) (bg x hx) (bh x hx) (w1 x hx)
    have p1 := mul_nonneg e1 NN
    have p2 := mul_nonneg e0 NN
    refine ⟨f1.trans (by nlinarith), f2.trans (by nlinarith), f3.trans (by nlinarith), (abs_add_le _ _).trans ?_⟩
    have t1 := pr (w2 x hx) (pr (bg x hx).1 (bh x hx).1)
    have t2 := pr (w1 x hx) f2
    rw [mul_assoc, mul_assoc, abs_mul 2, abs_mul 4, abs_two, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    have e : 2 * Λ / x₀ ^ 3 = 2 * (Λ / x₀ ^ 3) := by ring
    rw [e] at t1
    nlinarith
  · intro x hx
    obtain ⟨f1, f2, f3⟩ := fin x (hlt.trans hx) zero_le_one (cg x hx) (ch x hx) (hl x hx)
    have := mul_self_nonneg N₀
    exact ⟨f1.trans (by nlinarith), f2.trans (by nlinarith), f3.trans (by nlinarith)⟩

/-! ## B. The kernel for the two factors -/

/-- `(A, B) ↦ (A, -B)`. -/
noncomputable def mixSC : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `(A, B) ↦ (B, 0)`. -/
noncomputable def mixCC : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

/-- `(A, B) ↦ (0, -A)`. -/
noncomputable def mixSS : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma norm_mix_le : ‖mixSC‖ ≤ 1 ∧ ‖mixCC‖ ≤ 1 ∧ ‖mixSS‖ ≤ 1 := by
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_⟩ <;> rw [one_mul]
  · change ‖(x.1, -x.2)‖ ≤ _
    rw [Prod.norm_mk, norm_neg, Prod.norm_def]
  · change ‖(x.2, (0 : ℝ))‖ ≤ _
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]; exact norm_snd_le x
  · change ‖((0 : ℝ), -x.1)‖ ≤ _
    rw [Prod.norm_mk, norm_zero, norm_neg, max_eq_right (norm_nonneg _)]; exact norm_fst_le x

/-- A function times a fixed matrix. -/
noncomputable def lift (a : ℝ) (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Lp ℝ 1 (volume.restrict (Ioi a)) →L[ℝ] Kernel (ℝ × ℝ) a :=
  (ContinuousLinearMap.toSpanSingleton ℝ M).compLpL 1 (volume.restrict (Ioi a))

lemma norm_lift_le {a : ℝ} {M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hM : ‖M‖ ≤ 1) (f : Lp ℝ 1 (volume.restrict (Ioi a))) :
    ‖lift a M f‖ ≤ 1 * ‖f‖ := by
  refine (ContinuousLinearMap.norm_compLp_le (ContinuousLinearMap.toSpanSingleton ℝ M) f).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  gcongr

lemma lift_coe {a : ℝ} {M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (f : Lp ℝ 1 (volume.restrict (Ioi a))) :
    ∀ᵐ s ∂volume.restrict (Ioi a), lift a M f s = f s • M :=
  (ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton ℝ M) f).mono fun _ hs => hs

/-- **The kernel** of the integral equation for the two factors. -/
noncomputable def tailOp (U : ℝ → ℝ) (l : ℕ) (a k : ℝ) : Kernel (ℝ × ℝ) a :=
  k⁻¹ • (lift a mixSC (kern a (piece U 0 (fun x => freeS l x * freeC l x) k)) +
    (lift a mixCC (kern a (piece U 0 (fun x => freeC l x * freeC l x) k)) +
      lift a mixSS (kern a (piece U 0 (fun x => freeS l x * freeS l x) k))))

/-- `1/k` with the scale `a ≥ 1/k`. -/
lemma slopesLe_inv {a k₀ : ℝ} (hk : 0 < k₀) (ha : 1 ≤ k₀ * a) : SlopesLe (fun k : ℝ => k⁻¹) k₀ (2 / k₀) a := by
  have h1 : ∀ᶠ k in 𝓝 k₀, HasDerivAt (fun k : ℝ => k⁻¹) (-(k ^ 2)⁻¹) k := by
    filter_upwards [Ioi_mem_nhds hk] with k hk using hasDerivAt_inv (ne_of_gt hk)
  have h2 : HasDerivAt (fun k : ℝ => -(k ^ 2)⁻¹) (2 / k₀ ^ 3) k₀ := by
    refine (((hasDerivAt_pow 2 k₀).inv (by positivity)).neg).congr_deriv ?_
    field_simp
    norm_num
    ring
  have h3 : 1 / k₀ ≤ a := by rw [div_le_iff₀ hk]; linarith
  have h4 : 0 < 1 / k₀ := by positivity
  refine SlopesLe.of_hasDerivAt (contDiffAt_inv ℝ hk.ne') h1 h2 ?_ ?_ ?_
  · rw [Real.norm_of_nonneg (by positivity), inv_eq_one_div]; gcongr; norm_num
  · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    calc (k₀ ^ 2)⁻¹ = 1 / k₀ * (1 / k₀) := by field_simp
      _ ≤ 2 / k₀ * a := by gcongr; norm_num
  · rw [Real.norm_of_nonneg (by positivity)]
    calc 2 / k₀ ^ 3 = 2 / k₀ * (1 / k₀) ^ 2 := by field_simp
      _ ≤ _ := by gcongr

/-- **The kernel depends smoothly on the wave number.** `N₀` bounds the free waves beyond `k₀a`. -/
theorem tailOp_slopes {U : ℝ → ℝ} {l : ℕ} {a D k₀ N₀ : ℝ} (hU : Measurable U) (ha : 0 < a) (hD : ∀ s, a < s → |U s| ≤ D / s ^ 6)
    (hk : 0 < k₀) (h1 : 1 ≤ k₀ * a) (hN : FreeBound l (k₀ * a) N₀) (hl : ∀ x, k₀ * a < x → |freeCoeff l x| ≤ 1) :
    SlopesLe (tailOp U l a) k₀ (96 * N₀ ^ 2 * D / (k₀ * a ^ 5)) a := by
  obtain ⟨N, -, hN'⟩ := exists_freeBound l (x₀ := k₀ * a / 2) (by positivity)
  have bS : ∀ x, k₀ * a / 2 < x → |freeS l x| ≤ N ∧ |freeS' l x| ≤ N := fun x hx => ⟨(hN' x hx).1, (hN' x hx).2.2.1⟩
  have bC : ∀ x, k₀ * a / 2 < x → |freeC l x| ≤ N ∧ |freeC' l x| ≤ N := fun x hx => ⟨(hN' x hx).2.1, (hN' x hx).2.2.2⟩
  have cS : ∀ x, k₀ * a < x → |freeS l x| ≤ N₀ ∧ |freeS' l x| ≤ N₀ := fun x hx => ⟨(hN x hx).1, (hN x hx).2.2.1⟩
  have cC : ∀ x, k₀ * a < x → |freeC l x| ≤ N₀ ∧ |freeC' l x| ≤ N₀ := fun x hx => ⟨(hN x hx).2.1, (hN x hx).2.2.2⟩
  obtain ⟨m1, m2, m3⟩ := norm_mix_le
  have s1 := ((isFree_freeS l).kernel_slopes (isFree_freeC l) hU ha hD hk bS bC cS cC hl).clm (lift a mixSC) zero_le_one (norm_lift_le m1)
  have s2 := ((isFree_freeC l).kernel_slopes (isFree_freeC l) hU ha hD hk bC bC cC cC hl).clm (lift a mixCC) zero_le_one (norm_lift_le m2)
  have s3 := ((isFree_freeS l).kernel_slopes (isFree_freeS l) hU ha hD hk bS bS cS cS hl).clm (lift a mixSS) zero_le_one (norm_lift_le m3)
  have := (slopesLe_inv hk h1).smul ha.le (s1.add (s2.add s3))
  have e : 4 * (2 / k₀ * (1 * (4 * N₀ ^ 2 * D / a ^ 5) + (1 * (4 * N₀ ^ 2 * D / a ^ 5) + 1 * (4 * N₀ ^ 2 * D / a ^ 5)))) =
      96 * N₀ ^ 2 * D / (k₀ * a ^ 5) := by field_simp; ring
  rw [e] at this
  exact this

/-- The kernel as a function. -/
lemma tailOp_apply {U : ℝ → ℝ} {l : ℕ} {a D k : ℝ} (hU : Measurable U) (ha : 0 < a) (hD : ∀ s, a < s → |U s| ≤ D / s ^ 6)
    (hk : 0 < k) : ∀ᵐ s ∂volume.restrict (Ioi a), ∀ y : ℝ × ℝ, tailOp U l a k s y =
      (U s * (y.1 * freeS l (k * s) + y.2 * freeC l (k * s)) * freeC l (k * s) / k,
        -(U s * (y.1 * freeS l (k * s) + y.2 * freeC l (k * s)) * freeS l (k * s) / k)) := by
  obtain ⟨N, -, hN⟩ := exists_freeBound l (x₀ := k * a) (by positivity)
  have int : ∀ {g g' h h' : ℝ → ℝ}, IsFree l g g' → IsFree l h h' → (∀ x, k * a < x → |g x| ≤ N) → (∀ x, k * a < x → |h x| ≤ N) →
      IntegrableOn (piece U 0 (fun x => g x * h x) k) (Ioi a) := fun hg hh bg bh =>
    integrable_piece hU ha hD (by lia) (Q := N * N) (fun x hx => by
      rw [abs_mul]; exact mul_le_mul (bg x hx) (bh x hx) (abs_nonneg _) ((abs_nonneg _).trans (bg x hx))) hk
      fun x hx => (hg.prod₁ hh hx).continuousAt.continuousWithinAt
  have bS := fun x hx => (hN x hx).1
  have bC := fun x hx => (hN x hx).2.1
  have i1 := kern_coe (int (isFree_freeS l) (isFree_freeC l) bS bC)
  have i2 := kern_coe (int (isFree_freeC l) (isFree_freeC l) bC bC)
  have i3 := kern_coe (int (isFree_freeS l) (isFree_freeS l) bS bS)
  rw [tailOp]
  filter_upwards [i1, i2, i3, Lp.coeFn_smul k⁻¹ (lift a mixSC (kern a (piece U 0 (fun x => freeS l x * freeC l x) k)) +
    (lift a mixCC (kern a (piece U 0 (fun x => freeC l x * freeC l x) k)) +
      lift a mixSS (kern a (piece U 0 (fun x => freeS l x * freeS l x) k)))),
    Lp.coeFn_add (lift a mixSC (kern a (piece U 0 (fun x => freeS l x * freeC l x) k)))
      (lift a mixCC (kern a (piece U 0 (fun x => freeC l x * freeC l x) k)) +
      lift a mixSS (kern a (piece U 0 (fun x => freeS l x * freeS l x) k))),
    Lp.coeFn_add (lift a mixCC (kern a (piece U 0 (fun x => freeC l x * freeC l x) k)))
      (lift a mixSS (kern a (piece U 0 (fun x => freeS l x * freeS l x) k))),
    lift_coe (M := mixSC) (kern a (piece U 0 (fun x => freeS l x * freeC l x) k)),
    lift_coe (M := mixCC) (kern a (piece U 0 (fun x => freeC l x * freeC l x) k)),
    lift_coe (M := mixSS) (kern a (piece U 0 (fun x => freeS l x * freeS l x) k))] with s e1 e2 e3 e4 e5 e6 e7 e8 e9 y
  rw [e4, Pi.smul_apply, e5, Pi.add_apply, e6, Pi.add_apply, e7, e8, e9, e1, e2, e3]
  simp only [piece, pow_zero, mul_one]
  ext
  · change k⁻¹ * (U s * (freeS l (k * s) * freeC l (k * s)) * y.1 + (U s * (freeC l (k * s) * freeC l (k * s)) * y.2 +
      U s * (freeS l (k * s) * freeS l (k * s)) * 0)) = _
    field_simp
    ring
  · change k⁻¹ * (U s * (freeS l (k * s) * freeC l (k * s)) * -y.2 + (U s * (freeC l (k * s) * freeC l (k * s)) * 0 +
      U s * (freeS l (k * s) * freeS l (k * s)) * -y.1)) = _
    field_simp
    ring

/-! ## C. The limits of the two factors -/

namespace LongTail

variable {L : LongTail} {D R k : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
include hR hD hk

/-- The two factors of a partial wave. -/
noncomputable def factorPair (L : LongTail) (l : ℕ) (k r : ℝ) : ℝ × ℝ := (L.sineFactor l k r, L.cosineFactor l k r)

/-- **The limits of the two factors** as the value far away of the integral equation. -/
theorem farValue_eq (l : ℕ) {a : ℝ} (hRa : R ≤ a) (hm : ‖tailOp L.U l a k‖ < 1) :
    farValue (tailOp L.U l a k) (L.factorPair l k a) = (L.farSin l k, L.farCos l k) := by
  have hR0 : 0 < R := L.core_nonneg.trans_lt hR
  have ha0 : 0 < a := hR0.trans_le hRa
  obtain ⟨t1, t2, -⟩ := tendsto_factors hR hD hk l
  have ht : Tendsto (L.factorPair l k) atTop (𝓝 (L.farSin l k, L.farCos l k)) := t1.prodMk_nhds t2
  have hT := L.tailWave l k hR
  have fd := fun {b} (hb : a ≤ b) => hT.factors_deriv hk hR0 hRa hb
  have hc : ContinuousOn (L.factorPair l k) (Ici a) := by
    intro r hr
    have h1 := (fd (b := r + 1) (by linarith [mem_Ici.1 hr])).1
    have hmem : r ∈ uIcc a (r + 1) := by rw [uIcc_of_le (by linarith [mem_Ici.1 hr])]; exact ⟨hr, by linarith⟩
    have hnh : uIcc a (r + 1) ∈ 𝓝[Ici a] r := by
      rw [uIcc_of_le (by linarith [mem_Ici.1 hr]), ← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
    exact ((h1.1.continuousOn r hmem).prodMk (h1.2.continuousOn r hmem)).mono_of_mem_nhdsWithin hnh
  obtain ⟨B, hB⟩ : ∃ B, ∀ r, a ≤ r → ‖L.factorPair l k r‖ ≤ B := by
    obtain ⟨X, hX⟩ := eventually_atTop.1 (ht.norm.eventually_lt_const (lt_add_one _))
    obtain ⟨N, hN⟩ := (isCompact_Icc (a := a) (b := X)).exists_bound_of_continuousOn (hc.mono Icc_subset_Ici_self)
    refine ⟨max N (‖(L.farSin l k, L.farCos l k)‖ + 1), fun r hr => ?_⟩
    rcases le_total r X with h1 | h1
    · exact (hN r ⟨hr, h1⟩).trans (le_max_left _ _)
    · exact (hX r h1).le.trans (le_max_right _ _)
  refine tendsto_nhds_unique (tendsto_farValue hm hc hB fun r hr => ?_) ht
  obtain ⟨⟨a1, a2⟩, hd⟩ := fd hr
  have hU := L.boundedBy.meas
  have hD' : ∀ s, a < s → |L.U s| ≤ D / s ^ 6 := fun s hs => hD s (hRa.trans_lt hs)
  have hap := tailOp_apply (l := l) hU ha0 hD' hk
  rw [ae_restrict_iff' measurableSet_Ioi] at hap
  have ne2 : ∀ᵐ y : ℝ, y ≠ r := by simp [ae_iff]
  have e1 : ∀ᵐ s, s ∈ Ι a r → tailOp L.U l a k s (L.factorPair l k s) = (deriv (L.sineFactor l k) s, deriv (L.cosineFactor l k) s) := by
    filter_upwards [hap, hd, ne2] with s h1 h2 h3 hs
    rw [uIoc_of_le hr] at hs
    obtain ⟨h4, h5⟩ := h2 ⟨hs.1, hs.2.lt_of_ne h3⟩
    have hs0 : s ≠ 0 := (ha0.trans hs.1).ne'
    have h6 := (eq_freeMix l hk.ne' hs0 (L.radial l k) (L.radialSlope l k)).1
    rw [freeMix] at h6
    change HasDerivAt (L.sineFactor l k) _ s at h4
    change HasDerivAt (L.cosineFactor l k) _ s at h5
    rw [h1 hs.1, h4.deriv, h5.deriv]
    rw [h6]
    rfl
  rw [intervalIntegral.integral_congr_ae e1]
  have i1 := a1.intervalIntegrable_deriv
  have i2 := a2.intervalIntegrable_deriv
  have ip : IntervalIntegrable (fun s => (deriv (L.sineFactor l k) s, deriv (L.cosineFactor l k) s)) volume a r :=
    ⟨i1.1.prodMk i2.1, i1.2.prodMk i2.2⟩
  have c1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm ip
  have c2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm ip
  have q1 : (∫ s in a..r, (deriv (L.sineFactor l k) s, deriv (L.cosineFactor l k) s)).1 = L.sineFactor l k r - L.sineFactor l k a :=
    c1.symm.trans a1.integral_deriv_eq_sub
  have q2 : (∫ s in a..r, (deriv (L.sineFactor l k) s, deriv (L.cosineFactor l k) s)).2 = L.cosineFactor l k r - L.cosineFactor l k a :=
    c2.symm.trans a2.integral_deriv_eq_sub
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, q1]; exact (add_sub_cancel _ _).symm
  · rw [Prod.snd_add, q2]; exact (add_sub_cancel _ _).symm

omit hD hk hR in
lemma contDiffAt_free_at (l : ℕ) {a : ℝ} (ha : 0 < a) (hk : 0 < k) : ContDiffAt ℝ 2 (fun k => freeS l (k * a)) k ∧
    ContDiffAt ℝ 2 (fun k => freeC l (k * a)) k ∧ ContDiffAt ℝ 2 (fun k => freeS' l (k * a)) k ∧
      ContDiffAt ℝ 2 (fun k => freeC' l (k * a)) k := by
  have hka : 0 < k * a := mul_pos hk ha
  have hlin : ContDiffAt ℝ 2 (fun k : ℝ => k * a) k := contDiffAt_id.mul contDiffAt_const
  have key : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ 2 f (k * a) → ContDiffAt ℝ 2 (fun k => f (k * a)) k := fun {f} hf =>
    ContDiffAt.comp (g := f) (f := fun k : ℝ => k * a) k hf hlin
  exact ⟨key ((isFree_freeS l).contDiffAt hka).1, key ((isFree_freeC l).contDiffAt hka).1,
    key ((isFree_freeS l).contDiffAt hka).2, key ((isFree_freeC l).contDiffAt hka).2⟩

omit hD in
lemma contDiffAt_factorPair (l : ℕ) {a : ℝ} (hRa : R ≤ a) : ContDiffAt ℝ 2 (fun k => L.factorPair l k a) k := by
  have ha0 : 0 < a := (L.core_nonneg.trans_lt hR).trans_le hRa
  obtain ⟨f1, f2, f3, f4⟩ := contDiffAt_free_at (k := k) l ha0 hk
  obtain ⟨u1, u2⟩ := L.contDiff_radial l (hR.le.trans hRa) (n := 2)
  have hi : ContDiffAt ℝ 2 (fun k : ℝ => k) k := contDiffAt_id
  exact (((u2.contDiffAt.mul f2).sub (u1.contDiffAt.mul (hi.mul f4))).div hi hk.ne').prodMk
    ((((u2.contDiffAt.mul f1).sub (u1.contDiffAt.mul (hi.mul f3))).div hi hk.ne').neg)

/-- **The limits of the two factors have two continuous slopes in the wave number.** -/
theorem contDiffAt_far (l : ℕ) : ContDiffAt ℝ 2 (fun k => (L.farSin l k, L.farCos l k)) k := by
  have hR0 : 0 < R := L.core_nonneg.trans_lt hR
  have hD0 : 0 ≤ D := TailWave.tail_const_nonneg hR0 hD
  -- a distance beyond which the kernel is small
  obtain ⟨N, hN0, hN⟩ := exists_freeBound l (one_pos)
  set Λ : ℝ := l * (l + 1) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set a := R + 1 / k + Λ / k + 1 + 96 * N ^ 2 * D / k with ha
  have hs1 : 0 < 1 / k := by positivity
  have hs2 : 0 ≤ Λ / k := by positivity
  have hs3 : 0 ≤ 96 * N ^ 2 * D / k := by positivity
  have hRa : R ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hka : 1 + Λ ≤ k * a := by
    have : 1 / k + Λ / k ≤ a := by linarith
    calc 1 + Λ = k * (1 / k + Λ / k) := by field_simp
      _ ≤ _ := by gcongr
  have hS := tailOp_slopes (N₀ := N) L.boundedBy.meas ha0 (fun s hs => hD s (hRa.trans_lt hs)) hk (by linarith)
    (fun x hx => hN x (by linarith)) fun x hx => by
      have hx1 : 1 + Λ < x := hka.trans_lt hx
      have h2 : Λ ≤ x ^ 2 := by nlinarith
      have hx0 : 0 < x := by linarith
      have h3 : Λ / x ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h2
      have h4 : 0 ≤ Λ / x ^ 2 := by positivity
      rw [freeCoeff, abs_le]; constructor <;> linarith
  have hm : ‖tailOp L.U l a k‖ < 1 := by
    refine hS.size.trans_lt ?_
    rw [div_lt_one (by positivity)]
    have h1 : 96 * N ^ 2 * D < k * a := by
      have : 96 * N ^ 2 * D / k < a := by linarith
      rw [div_lt_iff₀ hk] at this
      linarith
    have h2 : a ≤ a ^ 5 := le_self_pow₀ ha1 (by norm_num)
    exact h1.trans_le (by gcongr)
  refine (contDiffAt_farValue hS.smooth (contDiffAt_factorPair hR hk l hRa) hm).congr_of_eventuallyEq ?_
  filter_upwards [hS.smooth.continuousAt.norm.eventually_lt_const hm, Ioi_mem_nhds hk] with k' h1 h2
  exact (farValue_eq hR hD h2 l hRa h1).symm

/-- **The amplitude of each partial wave has two continuous slopes in the wave number.** -/
theorem contDiffAt_partialAmplitude (l : ℕ) : ContDiffAt ℝ 2 (L.partialAmplitude l) k := by
  have h1 := contDiffAt_far hR hD hk l
  have hA : ContDiffAt ℝ 2 (fun k => (L.farSin l k : ℂ)) k := Complex.ofRealCLM.contDiff.contDiffAt.comp k h1.fst
  have hB : ContDiffAt ℝ 2 (fun k => (L.farCos l k : ℂ)) k := Complex.ofRealCLM.contDiff.contDiffAt.comp k h1.snd
  have hi : ContDiffAt ℝ 2 (fun k : ℝ => (k : ℂ)) k := Complex.ofRealCLM.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun k : ℝ => ((L.farCos l k : ℂ) * (k : ℂ)⁻¹) * ((L.farSin l k : ℂ) - Complex.I * L.farCos l k)⁻¹) k :=
    (hB.mul (hi.inv (Complex.ofReal_ne_zero.2 hk.ne'))).mul ((hA.sub (contDiffAt_const.mul hB)).inv (farFactor_ne_zero hR hD hk l))
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun k => ?_)
  rw [partialAmplitude, div_eq_mul_inv]
  push_cast
  rw [div_eq_mul_inv]

end LongTail

end PhyslibColdAtoms.Scattering
