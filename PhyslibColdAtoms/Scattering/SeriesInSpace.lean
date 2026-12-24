/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Tannery
import PhyslibColdAtoms.Scattering.Legendre
import PhyslibColdAtoms.Scattering.PWaveSpace

/-!
# A series of partial waves in space

## Overview

One partial wave `G(r) P_l(cos ϑ)`, with `r = |x|` and `cos ϑ = x·e/|x|`, has the Laplacian
`(G'' + 2G'/r - l(l+1)G/r²) P_l(cos ϑ)`. For a series of them the Laplacian may be taken term by
term, when the radial functions, their slopes and the Lipschitz constants of the slopes have bounds
`M_l` near the point with `Σ (l+1)⁵ M_l < ∞`. Second derivatives of the radial functions are needed
only at the point itself, as for a potential with jumps elsewhere.

## Key results

* `abs_legendre'_le`, `abs_legendre''_le` : `|P_l'| ≤ (l+1)²` and `|P_l''| ≤ (l+1)⁴` on `[-1, 1]`.
* `BoundedLip.hasFDerivAt_tsum` : the derivative of a series at a point, from bounds on the terms and
  their Lipschitz constants alone.
* `laplacian_partialWave` : the Laplacian of one term.
* `laplacian_series`, `laplacian_series_eq` : the Laplacian of the series.
-/

namespace PhyslibColdAtoms.Scattering

open Set Filter InnerProductSpace Laplacian
open scoped Topology

/-! ## A. Slopes of the Legendre polynomials -/

lemma legendre''_succ (l : ℕ) (x : ℝ) :
    legendre'' (l + 1) x = x * legendre'' l x + (l + 2) * legendre' l x := by
  have h1 := hasDerivAt_legendre' (l + 1) x
  have h2 : HasDerivAt (legendre' (l + 1))
      (1 * legendre' l x + x * legendre'' l x + (l + 1) * legendre' l x) x := by
    have := ((hasDerivAt_id x).mul (hasDerivAt_legendre' l x)).add
      ((hasDerivAt_legendre l x).const_mul ((l : ℝ) + 1))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [legendre'_succ]
  rw [h1.unique h2]
  ring

/-- `|P_l'| ≤ (l+1)²` on `[-1, 1]`. -/
lemma abs_legendre'_le (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |legendre' l x| ≤ ((l : ℝ) + 1) ^ 2 := by
  induction l with
  | zero => simp [legendre', legendreP]
  | succ l ih =>
    have h := abs_legendre_le_one l hx
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    rw [legendre'_succ]
    calc |x * legendre' l x + (l + 1) * legendre l x|
        ≤ |x| * |legendre' l x| + (l + 1) * |legendre l x| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l + 1)]
      _ ≤ 1 * ((l : ℝ) + 1) ^ 2 + (l + 1) * 1 := by gcongr
      _ ≤ _ := by push_cast; nlinarith

/-- `|P_l''| ≤ (l+1)⁴` on `[-1, 1]`. -/
lemma abs_legendre''_le (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |legendre'' l x| ≤ ((l : ℝ) + 1) ^ 4 := by
  induction l with
  | zero => simp [legendre'', legendreP]
  | succ l ih =>
    have h := abs_legendre'_le l hx
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    rw [legendre''_succ]
    calc |x * legendre'' l x + (l + 2) * legendre' l x|
        ≤ |x| * |legendre'' l x| + (l + 2) * |legendre' l x| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l + 2)]
      _ ≤ 1 * ((l : ℝ) + 1) ^ 4 + (l + 2) * ((l : ℝ) + 1) ^ 2 := by gcongr
      _ ≤ _ := by push_cast; nlinarith [pow_nonneg hl 2, pow_nonneg hl 3]

/-! ## B. Functions with a bound and a Lipschitz constant -/

section BL

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- `f` is bounded by `M` on `s`, and `M` is a Lipschitz constant there. -/
structure BoundedLip (s : Set E) (f : E → F) (M : ℝ) : Prop where
  /-- The bound. -/
  le : ∀ x ∈ s, ‖f x‖ ≤ M
  /-- The Lipschitz constant. -/
  lip : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ M * ‖x - y‖

namespace BoundedLip

variable {s t : Set E} {f g : E → F} {M N : ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma mono_set (h : BoundedLip s f M) (hst : t ⊆ s) : BoundedLip t f M :=
  ⟨fun x hx => h.le x (hst hx), fun x hx y hy => h.lip x (hst hx) y (hst hy)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma mono (h : BoundedLip s f M) (hMN : M ≤ N) : BoundedLip s f N :=
  ⟨fun x hx => (h.le x hx).trans hMN, fun x hx y hy => (h.lip x hx y hy).trans (by gcongr)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma add (hf : BoundedLip s f M) (hg : BoundedLip s g N) :
    BoundedLip s (fun x => f x + g x) (M + N) := by
  refine ⟨fun x hx => norm_add_le_of_le (hf.le x hx) (hg.le x hx), fun x hx y hy => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact norm_add_le_of_le (hf.lip x hx y hy) (hg.lip x hx y hy)

omit [NormedSpace ℝ E] in
lemma smul {a : E → ℝ} (ha : BoundedLip s a M) (hg : BoundedLip s g N) :
    BoundedLip s (fun x => a x • g x) (2 * M * N) := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · have hM := (norm_nonneg _).trans (ha.le x hx)
    have hN := (norm_nonneg _).trans (hg.le x hx)
    rw [norm_smul]
    calc ‖a x‖ * ‖g x‖ ≤ M * N := by gcongr; exacts [ha.le x hx, hg.le x hx]
      _ ≤ _ := by nlinarith [mul_nonneg hM hN]
  · have hM := (norm_nonneg _).trans (ha.le x hx)
    have hN := (norm_nonneg _).trans (hg.le x hx)
    have e : a x • g x - a y • g y = a x • (g x - g y) + (a x - a y) • g y := by module
    rw [e]
    calc ‖a x • (g x - g y) + (a x - a y) • g y‖
        ≤ ‖a x‖ * ‖g x - g y‖ + ‖a x - a y‖ * ‖g y‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul]
      _ ≤ M * (N * ‖x - y‖) + (M * ‖x - y‖) * N := by
          gcongr
          exacts [ha.le x hx, hg.lip x hx y hy, ha.lip x hx y hy, hg.le y hy]
      _ = _ := by ring

omit [NormedSpace ℝ E] in
lemma clm (L : F →L[ℝ] F') {C : ℝ} (hL : ∀ v, ‖L v‖ ≤ C * ‖v‖) (hC : 0 ≤ C)
    (hf : BoundedLip s f M) : BoundedLip s (fun x => L (f x)) (C * M) := by
  refine ⟨fun x hx => (hL _).trans (by gcongr; exact hf.le x hx), fun x hx y hy => ?_⟩
  rw [← map_sub, mul_assoc]
  exact (hL _).trans (by gcongr; exact hf.lip x hx y hy)

/-- Any function that is once continuously differentiable at `x` is of this kind nearby. -/
lemma exists_of_contDiffAt {x : E} (hf : ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t f C := by
  obtain ⟨K, t, ht, hK⟩ := hf.exists_lipschitzOnWith
  have hb : ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ ‖f x‖ + 1 :=
    (hf.continuousAt.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  refine ⟨max K (‖f x‖ + 1), le_max_of_le_left K.2, ?_⟩
  filter_upwards [eventually_smallSets_subset.2 (inter_mem ht hb)] with s hs
  refine ⟨fun y hy => (hs hy).2.trans (le_max_right _ _), fun y hy z hz => ?_⟩
  refine (hK.norm_sub_le (hs hy).1 (hs hz).1).trans ?_
  gcongr
  exact le_max_left _ _

/-- **The derivative of a series at one point**, from summable bounds and Lipschitz constants of the
terms, when each term is differentiable at that point. -/
theorem hasFDerivAt_tsum [CompleteSpace F] {f : ℕ → E → F} {f' : ℕ → E →L[ℝ] F} {L : ℕ → ℝ}
    (hL : Summable L) {x : E} (hs : s ∈ 𝓝 x) (hf : ∀ l, BoundedLip s (f l) (L l))
    (hd : ∀ l, HasFDerivAt (f l) (f' l) x) :
    HasSum f' (∑' l, f' l) ∧ HasFDerivAt (fun y => ∑' l, f l y) (∑' l, f' l) x := by
  have hx : x ∈ s := mem_of_mem_nhds hs
  have h0 : ∀ l, 0 ≤ L l := fun l => (norm_nonneg _).trans ((hf l).le x hx)
  have hn : ∀ l, ‖f' l‖ ≤ L l := fun l => (hd l).le_of_lip' (h0 l) (by
    filter_upwards [hs] with y hy using (hf l).lip y hy x hx)
  have hs' : Summable f' := .of_norm_bounded hL hn
  have hsum : ∀ y ∈ s, Summable fun l => f l y := fun y hy =>
    .of_norm_bounded hL fun l => (hf l).le y hy
  refine ⟨hs'.hasSum, hasFDerivAt_iff_tendsto.2 ?_⟩
  set q : ℕ → E → ℝ := fun l y => ‖y - x‖⁻¹ * ‖f l y - f l x - f' l (y - x)‖
  have hq : ∀ l, ∀ y ∈ s, ‖q l y‖ ≤ 2 * L l := by
    intro l y hy
    have h1 : ‖f l y - f l x - f' l (y - x)‖ ≤ 2 * L l * ‖y - x‖ := by
      refine (norm_sub_le _ _).trans ?_
      have a := (hf l).lip y hy x hx
      have b := ((f' l).le_opNorm (y - x)).trans
        (mul_le_mul_of_nonneg_right (hn l) (norm_nonneg _))
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    rcases (norm_nonneg (y - x)).eq_or_lt with h | h
    · simp only [q]
      rw [← h]; simpa using h0 l
    · rw [inv_mul_le_iff₀ h]
      linarith
  have hlim : Tendsto (fun y => ∑' l, q l y) (𝓝 x) (𝓝 (∑' _ : ℕ, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence (hL.mul_left 2)
      (fun l => hasFDerivAt_iff_tendsto.1 (hd l)) (by
        filter_upwards [hs] with y hy l using hq l y hy)
  rw [tsum_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hlim
  filter_upwards [hs] with y hy
  have e : ∑' l, f l y - ∑' l, f l x - (∑' l, f' l) (y - x) =
      ∑' l, (f l y - f l x - f' l (y - x)) := by
    have h1 := ((ContinuousLinearMap.apply ℝ F (y - x)).hasSum hs'.hasSum)
    exact (((hsum y hy).hasSum.sub (hsum x hx).hasSum).sub h1).tsum_eq.symm
  have hqs : Summable fun l => ‖f l y - f l x - f' l (y - x)‖ := by
    refine .of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_) ((hL.mul_left 2).mul_right ‖y - x‖)
    refine (norm_sub_le _ _).trans ?_
    have a := (hf l).lip y hy x hx
    have b := ((f' l).le_opNorm (y - x)).trans (mul_le_mul_of_nonneg_right (hn l) (norm_nonneg _))
    linarith
  rw [e, tsum_mul_left]
  gcongr
  exact norm_tsum_le_tsum_norm hqs

end BoundedLip

end BL

/-! ## C. One partial wave -/

section Term

variable {e : Space3} (he : ‖e‖ = 1)

/-- The cosine `x·e/|x|` of the angle to the beam. -/
noncomputable def cosAngle (e x : Space3) : ℝ := inner ℝ e x * ‖x‖⁻¹

/-- The direction `x/|x|`, as a linear form. -/
noncomputable def radialForm (x : Space3) : Space3 →L[ℝ] ℝ := ‖x‖⁻¹ • innerSL ℝ x

/-- The derivative of the cosine. -/
noncomputable def angleForm (e x : Space3) : Space3 →L[ℝ] ℝ :=
  ‖x‖⁻¹ • innerSL ℝ e - (inner ℝ e x * (‖x‖ ^ 3)⁻¹) • innerSL ℝ x

include he in
lemma abs_cosAngle_le (x : Space3) : |cosAngle e x| ≤ 1 := by
  rw [cosAngle, abs_mul, abs_inv, abs_norm]
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [← div_eq_mul_inv, div_le_one h]
    simpa [he] using abs_real_inner_le_norm e x

lemma hasFDerivAt_radial_comp {g : ℝ → ℝ} {g' : ℝ} {x : Space3} (hx : x ≠ 0)
    (hg : HasDerivAt g g' ‖x‖) : HasFDerivAt (fun y : Space3 => g ‖y‖) (g' • radialForm x) x :=
  hg.comp_hasFDerivAt x (hasFDerivAt_norm hx)

lemma hasFDerivAt_cosAngle (e : Space3) {x : Space3} (hx : x ≠ 0) :
    HasFDerivAt (cosAngle e) (angleForm e x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h := ((innerSL ℝ e).hasFDerivAt (x := x)).mul
    (hasFDerivAt_radial_comp hx (hasDerivAt_inv hn))
  refine h.congr_fderiv ?_
  ext v
  simp only [radialForm, angleForm, add_apply, smul_apply, sub_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp
  ring

/-- The derivative of `G(|x|) P_l(cos ϑ)`. -/
noncomputable def waveForm (e : Space3) (l : ℕ) (G G' : ℝ → ℝ) (x : Space3) : Space3 →L[ℝ] ℝ :=
  (G' ‖x‖ * legendre l (cosAngle e x)) • radialForm x +
    (G ‖x‖ * legendre' l (cosAngle e x)) • angleForm e x

lemma hasFDerivAt_wave (e : Space3) (l : ℕ) {G G' : ℝ → ℝ} {x : Space3} (hx : x ≠ 0)
    (hG : HasDerivAt G (G' ‖x‖) ‖x‖) :
    HasFDerivAt (fun y => G ‖y‖ * legendre l (cosAngle e y)) (waveForm e l G G' x) x := by
  have h := (hasFDerivAt_radial_comp hx hG).mul
    ((hasDerivAt_legendre l _).comp_hasFDerivAt x (hasFDerivAt_cosAngle e hx))
  refine h.congr_fderiv ?_
  ext v
  simp only [waveForm, add_apply, smul_apply, smul_eq_mul, Function.comp]
  ring

/-- The second derivative of `G(|x|) P_l(cos ϑ)`: it exists, and its trace is the Laplacian. -/
lemma hasFDerivAt_waveForm (e : Space3) (he : ‖e‖ = 1) (l : ℕ) {G G' : ℝ → ℝ} {G'' : ℝ}
    {x : Space3} (hx : x ≠ 0) (hG : HasDerivAt G (G' ‖x‖) ‖x‖) (hG' : HasDerivAt G' G'' ‖x‖) :
    ∃ D : Space3 →L[ℝ] Space3 →L[ℝ] ℝ, HasFDerivAt (waveForm e l G G') D x ∧
      ∑ i : Fin 3, D (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        (G'' + 2 / ‖x‖ * G' ‖x‖ - l * (l + 1) / ‖x‖ ^ 2 * G ‖x‖) * legendre l (cosAngle e x) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  -- `D = A(y) y + B(y) e`
  set A : Space3 → ℝ := fun y => G' ‖y‖ * legendre l (cosAngle e y) * ‖y‖⁻¹ -
    G ‖y‖ * legendre' l (cosAngle e y) * (inner ℝ e y * (‖y‖ ^ 3)⁻¹)
  set B : Space3 → ℝ := fun y => G ‖y‖ * legendre' l (cosAngle e y) * ‖y‖⁻¹
  have hAB : waveForm e l G G' = fun y => A y • innerSL ℝ y + B y • innerSL ℝ e := by
    funext y
    simp only [waveForm, radialForm, angleForm, A, B]
    module
  have g0 := hasFDerivAt_radial_comp hx hG
  have g1 := hasFDerivAt_radial_comp hx hG'
  have p0 := (hasDerivAt_legendre l _).comp_hasFDerivAt x (hasFDerivAt_cosAngle e hx)
  have p1 := (hasDerivAt_legendre' l _).comp_hasFDerivAt x (hasFDerivAt_cosAngle e hx)
  have i1 := hasFDerivAt_radial_comp hx (hasDerivAt_inv hn)
  have i3 := hasFDerivAt_radial_comp hx ((hasDerivAt_pow 3 ‖x‖).inv (pow_ne_zero 3 hn))
  have s0 := (innerSL ℝ e).hasFDerivAt (x := x)
  have hA := ((g1.mul p0).mul i1).sub ((g0.mul p1).mul (s0.mul i3))
  have hB := (g0.mul p1).mul i1
  have hD := (hA.smul (innerSL ℝ (E := Space3)).hasFDerivAt (x := x)).add
    (hB.smul_const (innerSL ℝ e))
  refine ⟨_, by rw [hAB]; exact hD, ?_⟩
  have h8 : ∑ i : Fin 3, x i ^ 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  have h9 : ∑ i : Fin 3, e i * x i = inner ℝ e x := by
    simp [PiLp.inner_apply, mul_comm]
  have h10 : ∑ i : Fin 3, e i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, he, one_pow]
  have hode := legendre_ode l (cosAngle e x)
  have hs : inner ℝ e x = ‖x‖ * cosAngle e x := by rw [cosAngle]; field_simp
  set r := ‖x‖ with hr
  set c := cosAngle e x
  set s := inner ℝ e x
  set P := legendre l c
  set P₁ := legendre' l c
  set P₂ := legendre'' l c
  set a₁ := G'' * P * r⁻¹ ^ 2 - 2 * G' r * P₁ * s * r⁻¹ ^ 4 - G' r * P * r⁻¹ ^ 3 +
    G r * P₂ * s ^ 2 * r⁻¹ ^ 6 + 3 * G r * P₁ * s * r⁻¹ ^ 5
  set a₂ := G' r * P₁ * r⁻¹ ^ 2 - G r * P₂ * s * r⁻¹ ^ 4 - G r * P₁ * r⁻¹ ^ 3
  set b₂ := G r * P₂ * r⁻¹ ^ 2
  set A₀ := G' r * P * r⁻¹ - G r * P₁ * s * r⁻¹ ^ 3
  refine (Finset.sum_congr rfl fun i _ =>
    (?_ : _ = a₁ * x i ^ 2 + 2 * a₂ * (e i * x i) + b₂ * e i ^ 2 + A₀)).trans ?_
  · have e' : ∀ y z : Space3, (innerSL ℝ y) z = inner ℝ y z := fun _ _ => rfl
    have e₁ : inner ℝ (EuclideanSpace.single i (1 : ℝ) : Space3) (EuclideanSpace.single i 1) = (1 : ℝ) := by
      simp
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, radialForm, angleForm, Function.comp,
      Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, ContinuousLinearMap.smulRight_apply,
      e', EuclideanSpace.basisFun_apply, e₁, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      a₁, a₂, b₂, A₀, ← hr]
    rw [show inner ℝ e x = s from rfl, show legendre l (cosAngle e x) = P from rfl,
      show legendre' l (cosAngle e x) = P₁ from rfl]
    push_cast
    field_simp
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, h8, h9, h10]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a₁, a₂, b₂, A₀]
  rw [hs]
  have hG2 : P₂ * (1 - c ^ 2) = 2 * c * P₁ - l * (l + 1) * P := by linear_combination hode
  field_simp
  push_cast
  linear_combination G r * hG2

/-- **The Laplacian of one partial wave**:
`Δ(G(r) P_l(cos ϑ)) = (G'' + 2G'/r - l(l+1)G/r²) P_l(cos ϑ)`. -/
theorem laplacian_partialWave (e : Space3) (he : ‖e‖ = 1) (l : ℕ) {G G' : ℝ → ℝ} {G'' : ℝ}
    {x : Space3} (hx : x ≠ 0) (hG : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt G (G' r) r)
    (hG' : HasDerivAt G' G'' ‖x‖) :
    TwiceDiffAt (fun y : Space3 => G ‖y‖ * legendre l (cosAngle e y)) x ∧
      (Δ fun y : Space3 => G ‖y‖ * legendre l (cosAngle e y)) x =
        (G'' + 2 / ‖x‖ * G' ‖x‖ - l * (l + 1) / ‖x‖ ^ 2 * G ‖x‖) * legendre l (cosAngle e x) := by
  obtain ⟨D, hD, hT⟩ := hasFDerivAt_waveForm e he l hx hG.self_of_nhds hG'
  have h0 : ∀ᶠ y in 𝓝 x, HasFDerivAt (fun y => G ‖y‖ * legendre l (cosAngle e y))
      (waveForm e l G G' y) y := by
    filter_upwards [continuous_norm.continuousAt.eventually hG, isOpen_ne.mem_nhds hx] with y h1 h2
      using hasFDerivAt_wave e l h2 h1
  have hev : (fderiv ℝ fun y : Space3 => G ‖y‖ * legendre l (cosAngle e y)) =ᶠ[𝓝 x]
      waveForm e l G G' := h0.mono fun y hy => hy.fderiv
  refine ⟨⟨h0.mono fun y hy => hy.differentiableAt, hD.differentiableAt.congr_of_eventuallyEq hev⟩, ?_⟩
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ), ← hT]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, hev.fderiv_eq, hD.fderiv]
  rfl

end Term

/-! ## D. The series -/

section Series

variable {e : Space3} (he : ‖e‖ = 1)

/-- A radial function, as a function in space. -/
lemma BoundedLip.radial {g : ℝ → ℝ} {I : Set ℝ} {M : ℝ} (hg : BoundedLip I g M) {s : Set Space3}
    (hs : ∀ y ∈ s, ‖y‖ ∈ I) : BoundedLip s (fun y => g ‖y‖) M := by
  refine ⟨fun y hy => hg.le _ (hs y hy), fun y hy z hz => (hg.lip _ (hs y hy) _ (hs z hz)).trans ?_⟩
  have hM := (norm_nonneg _).trans (hg.le _ (hs y hy))
  gcongr
  exact abs_norm_sub_norm_le y z

/-- A function of the angle. -/
private lemma boundedLip_angle {p p' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t) {K C : ℝ}
    (h0 : ∀ t, |t| ≤ 1 → |p t| ≤ K) (h1 : ∀ t, |t| ≤ 1 → |p' t| ≤ K) {s : Set Space3}
    (hC : BoundedLip s (cosAngle e) C) (hC0 : 0 ≤ C) (he : ‖e‖ = 1) :
    BoundedLip s (fun y => p (cosAngle e y)) (K * (C + 1)) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h0 0 (by simp))
  refine ⟨fun y _ => (h0 _ (abs_cosAngle_le he y)).trans (by nlinarith), fun y hy z hz => ?_⟩
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := p) (f' := p')
    (C := K) (fun t _ => (hp t).hasDerivWithinAt) (fun t ht => h1 t (abs_le.2 ht))
    (abs_le.1 (abs_cosAngle_le he z)) (abs_le.1 (abs_cosAngle_le he y))
  refine h.trans ?_
  rw [mul_assoc]
  have := hC.lip y hy z hz
  have h3 := norm_nonneg (y - z)
  gcongr
  nlinarith

include he

/-- **The Laplacian of a series of partial waves** is taken term by term, and the sum is twice
differentiable. The second derivatives `G_l''` are needed at the radius `|x|` alone. -/
theorem laplacian_series {G G' : ℕ → ℝ → ℝ} {G'' M : ℕ → ℝ} {c : ℕ → ℂ} {x : Space3} (hx : x ≠ 0)
    {I : Set ℝ} (hI : I ∈ 𝓝 ‖x‖) (hG : ∀ l, ∀ r ∈ I, HasDerivAt (G l) (G' l r) r)
    (hG' : ∀ l, HasDerivAt (G' l) (G'' l) ‖x‖) (b0 : ∀ l, BoundedLip I (G l) (M l))
    (b1 : ∀ l, BoundedLip I (G' l) (M l)) (hc : ∀ l : ℕ, ‖c l‖ ≤ 2 * (l + 1))
    (hM : Summable fun l : ℕ => ((l : ℝ) + 1) ^ 5 * M l) :
    TwiceDiffAt (fun y => ∑' l, c l * (G l ‖y‖ * legendre l (cosAngle e y) : ℝ)) x ∧
      (Δ fun y => ∑' l, c l * (G l ‖y‖ * legendre l (cosAngle e y) : ℝ)) x =
        ∑' l, c l * ((G'' l + 2 / ‖x‖ * G' l ‖x‖ - l * (l + 1) / ‖x‖ ^ 2 * G l ‖x‖) *
          legendre l (cosAngle e x) : ℝ) := by
  have hM0 : ∀ l, 0 ≤ M l := fun l => (norm_nonneg _).trans ((b0 l).le _ (mem_of_mem_nhds hI))
  -- the fixed functions near the point
  have hn : ContDiffAt ℝ 1 (fun y : Space3 => ‖y‖⁻¹) x :=
    (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)
  have hn3 : ContDiffAt ℝ 1 (fun y : Space3 => (‖y‖ ^ 3)⁻¹) x :=
    ((contDiffAt_norm ℝ hx).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.2 hx))
  have hin : ContDiffAt ℝ 1 (fun y : Space3 => inner ℝ e y) x :=
    ((innerSL ℝ e).contDiff).contDiffAt
  have hid : ContDiffAt ℝ 1 (fun y : Space3 => innerSL ℝ y) x :=
    ((innerSL ℝ (E := Space3)).contDiff).contDiffAt
  obtain ⟨C₁, hC₁, k₁⟩ := BoundedLip.exists_of_contDiffAt (hin.mul hn : ContDiffAt ℝ 1 (cosAngle e) x)
  obtain ⟨C₂, hC₂, k₂⟩ := BoundedLip.exists_of_contDiffAt (hn.smul hid : ContDiffAt ℝ 1 radialForm x)
  obtain ⟨C₃, hC₃, k₃⟩ := BoundedLip.exists_of_contDiffAt
    ((hn.smul contDiffAt_const).sub ((hin.mul hn3).smul hid) : ContDiffAt ℝ 1 (angleForm e) x)
  have k₄ : ∀ᶠ t in (𝓝 x).smallSets, t ⊆ {y | y ≠ 0 ∧ ‖y‖ ∈ I} := eventually_smallSets_subset.2
    (inter_mem (isOpen_ne.mem_nhds hx) (continuous_norm.continuousAt.preimage_mem_nhds hI))
  obtain ⟨t, ht, hall⟩ := (((k₁.and k₂).and k₃).and k₄).exists_mem_basis_of_smallSets
    (nhds_basis_opens x)
  obtain ⟨⟨⟨b₁, b₂⟩, b₃⟩, h₄⟩ := hall
  have hq : ∀ l : ℕ, (1 : ℝ) ≤ (l : ℝ) + 1 := fun l => by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  -- the angular factors
  have p0 : ∀ l : ℕ, BoundedLip t (fun y => legendre l (cosAngle e y)) ((l + 1) ^ 4 * (C₁ + 1)) :=
    fun l => boundedLip_angle (hasDerivAt_legendre l)
      (fun u hu => (abs_legendre_le_one l hu).trans (one_le_pow₀ (hq l)))
      (fun u hu => (abs_legendre'_le l hu).trans (pow_le_pow_right₀ (hq l) (by norm_num)))
      b₁ hC₁ he
  have p1 : ∀ l : ℕ, BoundedLip t (fun y => legendre' l (cosAngle e y)) ((l + 1) ^ 4 * (C₁ + 1)) :=
    fun l => boundedLip_angle (hasDerivAt_legendre' l)
      (fun u hu => (abs_legendre'_le l hu).trans (pow_le_pow_right₀ (hq l) (by norm_num)))
      (fun u hu => abs_legendre''_le l hu) b₁ hC₁ he
  have r0 : ∀ l, BoundedLip t (fun y : Space3 => G l ‖y‖) (M l) := fun l =>
    (b0 l).radial fun y hy => (h₄ hy).2
  have r1 : ∀ l, BoundedLip t (fun y : Space3 => G' l ‖y‖) (M l) := fun l =>
    (b1 l).radial fun y hy => (h₄ hy).2
  -- the terms and their slopes
  set Q : ℕ → ℝ := fun l => 2 * M l * ((l + 1) ^ 4 * (C₁ + 1)) with hQ
  have hQ0 : ∀ l, 0 ≤ Q l := fun l => by have := hM0 l; positivity
  have t0 : ∀ l, BoundedLip t (fun y => G l ‖y‖ * legendre l (cosAngle e y)) (Q l) := fun l =>
    (r0 l).smul (p0 l)
  have t1 : ∀ l, BoundedLip t (waveForm e l (G l) (G' l)) (2 * Q l * C₂ + 2 * Q l * C₃) := fun l =>
    (((r1 l).smul (p0 l)).smul b₂).add (((r0 l).smul (p1 l)).smul b₃)
  have hsumQ : Summable fun l : ℕ => 2 * ((l : ℝ) + 1) * Q l := by
    refine (hM.mul_left (4 * (C₁ + 1))).congr fun l => ?_
    simp only [hQ]; ring
  -- the terms with their coefficients
  set L : ℕ → ℝ →L[ℝ] ℂ := fun l => ContinuousLinearMap.toSpanSingleton ℝ (c l)
  have hL : ∀ l v, L l v = c l * (v : ℂ) := fun l v => by
    simp [L, mul_comm]
  have hLn : ∀ l v, ‖L l v‖ ≤ 2 * ((l : ℝ) + 1) * ‖v‖ := fun l v => by
    rw [hL, norm_mul, Complex.norm_real]
    gcongr
    exact hc l
  set Λ : ℕ → (Space3 →L[ℝ] ℝ) →L[ℝ] Space3 →L[ℝ] ℂ := fun l =>
    ContinuousLinearMap.compL ℝ Space3 ℝ ℂ (L l)
  have hΛ : ∀ l A v, Λ l A v = c l * (A v : ℂ) := fun l A v => hL l (A v)
  have hΛn : ∀ l A, ‖Λ l A‖ ≤ 2 * ((l : ℝ) + 1) * ‖A‖ := fun l A => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖L l (A v)‖ ≤ 2 * ((l : ℝ) + 1) * ‖A v‖ := hLn l (A v)
      _ ≤ 2 * ((l : ℝ) + 1) * (‖A‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm v) (by positivity)
      _ = _ := by ring
  have f0 : ∀ l, BoundedLip t (fun y => c l * (G l ‖y‖ * legendre l (cosAngle e y) : ℝ))
      (2 * ((l : ℝ) + 1) * Q l) := fun l => by
    have := (t0 l).clm (L l) (hLn l) (by positivity)
    simpa only [hL] using this
  have f1 : ∀ l, BoundedLip t (fun y => Λ l (waveForm e l (G l) (G' l) y))
      (2 * ((l : ℝ) + 1) * (2 * Q l * C₂ + 2 * Q l * C₃)) := fun l =>
    (t1 l).clm (Λ l) (hΛn l) (by positivity)
  have hsum1 : Summable fun l : ℕ => 2 * ((l : ℝ) + 1) * (2 * Q l * C₂ + 2 * Q l * C₃) := by
    refine (hsumQ.mul_left (2 * C₂ + 2 * C₃)).congr fun l => ?_
    ring
  have d0 : ∀ l, ∀ y ∈ t, HasFDerivAt
      (fun y => c l * (G l ‖y‖ * legendre l (cosAngle e y) : ℝ))
      (Λ l (waveForm e l (G l) (G' l) y)) y := fun l y hy => by
    have h := (L l).hasFDerivAt.comp y (hasFDerivAt_wave e l (h₄ hy).1 (hG l _ (h₄ hy).2))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
    exact (hL l _).symm
  -- first derivative of the sum, near the point
  have D0 : ∀ y ∈ t, HasFDerivAt (fun y => ∑' l, c l * (G l ‖y‖ * legendre l (cosAngle e y) : ℝ))
      (∑' l, Λ l (waveForm e l (G l) (G' l) y)) y := fun y hy =>
    (BoundedLip.hasFDerivAt_tsum hsumQ (ht.2.mem_nhds hy) f0 fun l => d0 l y hy).2
  have hxt : t ∈ 𝓝 x := ht.2.mem_nhds ht.1
  have hev : (fderiv ℝ fun y => ∑' l, c l * (G l ‖y‖ * legendre l (cosAngle e y) : ℝ)) =ᶠ[𝓝 x]
      fun y => ∑' l, Λ l (waveForm e l (G l) (G' l) y) := by
    filter_upwards [hxt] with y hy using (D0 y hy).fderiv
  -- second derivative at the point
  choose D hD hT using fun l => hasFDerivAt_waveForm e he l hx (hG l _ (mem_of_mem_nhds hI)) (hG' l)
  obtain ⟨hS, hF⟩ := BoundedLip.hasFDerivAt_tsum hsum1 hxt f1 fun l =>
    (Λ l).hasFDerivAt.comp x (hD l)
  refine ⟨⟨?_, hF.differentiableAt.congr_of_eventuallyEq hev⟩, ?_⟩
  · filter_upwards [hxt] with y hy using (D0 y hy).differentiableAt
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, hev.fderiv_eq, hF.fderiv]
  have h5 : ∀ v : Space3, HasSum (fun l => c l * (D l v v : ℂ)) ((∑' l, (Λ l).comp (D l)) v v) := by
    intro v
    have h := (ContinuousLinearMap.apply ℝ ℂ v).hasSum
      ((ContinuousLinearMap.apply ℝ (Space3 →L[ℝ] ℂ) v).hasSum hS)
    exact h.congr_fun fun l => (hL l (D l v v)).symm
  refine ((hasSum_sum fun i (_ : i ∈ Finset.univ) =>
    h5 (EuclideanSpace.basisFun (Fin 3) ℝ i)).tsum_eq.symm.trans (tsum_congr fun l => ?_))
  rw [← hT l, ← Finset.mul_sum]
  push_cast
  rfl

/-- **A series of partial waves solves the wave equation** `Δψ = qψ` at a point, when each radial
function solves `G'' + 2G'/r - l(l+1)G/r² = qG` there. -/
theorem laplacian_series_eq {G G' : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {c : ℕ → ℂ} {q : ℝ} {x : Space3}
    (hx : x ≠ 0) {I : Set ℝ} (hI : I ∈ 𝓝 ‖x‖) (hG : ∀ l, ∀ r ∈ I, HasDerivAt (G l) (G' l r) r)
    (hG' : ∀ l : ℕ, HasDerivAt (G' l)
      ((l * (l + 1) / ‖x‖ ^ 2 + q) * G l ‖x‖ - 2 / ‖x‖ * G' l ‖x‖) ‖x‖)
    (b0 : ∀ l, BoundedLip I (G l) (M l)) (b1 : ∀ l, BoundedLip I (G' l) (M l))
    (hc : ∀ l : ℕ, ‖c l‖ ≤ 2 * (l + 1)) (hM : Summable fun l : ℕ => ((l : ℝ) + 1) ^ 5 * M l) :
    TwiceDiffAt (fun y => ∑' l, c l * (G l ‖y‖ * legendre l (cosAngle e y) : ℝ)) x ∧
      (Δ fun y => ∑' l, c l * (G l ‖y‖ * legendre l (cosAngle e y) : ℝ)) x =
        q * ∑' l, c l * (G l ‖x‖ * legendre l (cosAngle e x) : ℝ) := by
  obtain ⟨a, b⟩ := laplacian_series he hx hI hG hG' b0 b1 hc hM
  refine ⟨a, b.trans ?_⟩
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  push_cast
  ring

end Series

end PhyslibColdAtoms.Scattering
