/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WaveInSpace

/-!
# The scattering wave far away

## Overview

The wave `LongTail.waveInSpace` is the scattering wave with the amplitude `LongTail.fullAmplitude`:

`ψ(rn) = e^{ik·x} + f(n) e^{ikr}/r + o(1/r)`, uniformly in the direction `n`.

With `laplacian_waveInSpace` this makes the partial-wave series the wave of the two atoms in space,
for a finite range as well as for a `1/r⁶` tail, at any energy.

## Key results

* `LongTail.summable_partialAmplitude` : `Σ (2l+1)|f_l| < ∞`, without conditions on the waves.
* `LongTail.waveInSpace_eq` : the wave minus the plane wave, at every distance.
* `LongTail.tendstoUniformly_waveInSpace`, `LongTail.waveInSpace_far` : **the form far away**.
* `LongTail.two_atom_equation` : the Schrödinger equation of two atoms of any two masses.
* `ShortRange.laplacian_waveInSpace`, `ShortRange.waveInSpace_far` : the same for a finite range, with
  the amplitude `ShortRange.fullAmplitude`.

## Hypotheses

Of the potential only `|U| ≤ D/r⁶` from some distance on is used, and that it is bounded outside the
core. `OnlyWave` shows that no other wave has this form far away.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Constants InnerProductSpace Laplacian
open scoped Topology Interval

lemma norm_exp_neg (x : ℝ) : ‖Complex.exp (-(Complex.I * x))‖ = 1 := by
  rw [show -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- `i^l e^{-ix} (ĉ_l + iŝ_l)(x)` tends to `1`: `ĉ_l + iŝ_l` is the outgoing wave. -/
lemma tendsto_outgoing (l : ℕ) : Tendsto (fun x : ℝ => Complex.I ^ l * Complex.exp (-(Complex.I * x)) *
    (freeC l x + Complex.I * freeS l x)) atTop (𝓝 1) := by
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_freeC l)
  have h2 := ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_freeS l)).const_mul Complex.I
  have h3 := h1.add h2
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at h3
  have h4 : Tendsto (fun x : ℝ => Complex.I ^ l * Complex.exp (-(Complex.I * x)) *
      (freeC l x + Complex.I * freeS l x) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x => ‖((freeC l x - Real.cos (x - l * (Real.pi / 2)) : ℝ) : ℂ) +
      Complex.I * ((freeS l x - Real.sin (x - l * (Real.pi / 2)) : ℝ) : ℂ)‖) (fun x => ?_)
      (by simpa [Function.comp_def] using h3.norm)
    have e1 : Complex.I ^ l * Complex.exp (-(Complex.I * x)) *
        ((Real.cos (x - l * (Real.pi / 2)) : ℝ) + Complex.I * (Real.sin (x - l * (Real.pi / 2)) : ℝ)) = 1 := by
      have e2 : ((Real.cos (x - l * (Real.pi / 2)) : ℝ) : ℂ) +
          Complex.I * (Real.sin (x - l * (Real.pi / 2)) : ℝ) =
          Complex.exp (Complex.I * x) * Complex.exp (-(l * (Real.pi / 2 * Complex.I))) := by
        rw [← Complex.exp_add]
        push_cast
        rw [mul_comm Complex.I (Complex.sin _), ← Complex.exp_mul_I]
        congr 1
        ring
      rw [e2, Complex.exp_neg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
      field_simp
    have e3 : Complex.I ^ l * Complex.exp (-(Complex.I * x)) * (freeC l x + Complex.I * freeS l x) - 1 =
        Complex.I ^ l * Complex.exp (-(Complex.I * x)) *
          (((freeC l x - Real.cos (x - l * (Real.pi / 2)) : ℝ) : ℂ) +
            Complex.I * ((freeS l x - Real.sin (x - l * (Real.pi / 2)) : ℝ) : ℂ)) := by
      rw [← e1]; push_cast; ring
    rw [e3, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, norm_exp_neg, one_mul, one_mul]
  simpa using h4.add_const 1

/-- Terms with limits and a summable bound from some `l` on: the sum of the distances to the limits
tends to zero. -/
private lemma tendsto_tsum_weight {g : ℕ → ℝ → ℂ} {f : ℕ → ℂ} {b : ℕ → ℝ} {N : ℕ} {R : ℝ}
    (hg : ∀ l, Tendsto (g l) atTop (𝓝 (f l))) (hb : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * b l)
    (hN : ∀ l, N ≤ l → ∀ r, R ≤ r → ‖g l r‖ ≤ b l)
    (hf : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖f l‖) :
    Tendsto (fun r => ∑' l : ℕ, (2 * (l : ℝ) + 1) * ‖g l r - f l‖) atTop (𝓝 0) := by
  -- a bound for all terms at once, from some distance on
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ l, B l = (if l < N then 1 else 0) +
      (‖(2 * (l : ℝ) + 1) * b l‖ + (2 * (l : ℝ) + 1) * ‖f l‖) := ⟨_, fun _ => rfl⟩
  have hBs : Summable B := by
    have h1 : Summable fun l : ℕ => (if l < N then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun l hl =>
        ite_eq_right fun h => hl (Finset.mem_range.2 h)
    exact (h1.add (hb.norm.add hf)).congr fun l => (hB l).symm
  have h0 : ∀ l : ℕ, Tendsto (fun r => (2 * (l : ℝ) + 1) * ‖g l r - f l‖) atTop (𝓝 0) := fun l => by
    simpa using ((hg l).sub_const (f l)).norm.const_mul (2 * (l : ℝ) + 1)
  have hev : ∀ᶠ r in atTop, ∀ l : ℕ, ‖(2 * (l : ℝ) + 1) * ‖g l r - f l‖‖ ≤ B l := by
    have h1 : ∀ᶠ r in atTop, ∀ l ∈ Finset.range N, (2 * (l : ℝ) + 1) * ‖g l r - f l‖ ≤ 1 :=
      (Filter.eventually_all_finset _).2 fun l _ =>
        ((h0 l).eventually_lt_const one_pos).mono fun _ h => h.le
    filter_upwards [h1, eventually_ge_atTop R] with r hr hRr l
    have hl : (0 : ℝ) < 2 * l + 1 := by positivity
    rw [Real.norm_of_nonneg (by positivity), hB]
    have p1 := norm_nonneg ((2 * (l : ℝ) + 1) * b l)
    have p2 : 0 ≤ (2 * (l : ℝ) + 1) * ‖f l‖ := by positivity
    split_ifs with h
    · linarith [hr l (Finset.mem_range.2 h)]
    · have h2 := hN l (not_lt.1 h) r hRr
      have h3 := le_abs_self ((2 * (l : ℝ) + 1) * b l)
      have h4 := mul_le_mul_of_nonneg_left ((norm_sub_le (g l r) (f l)).trans
        (add_le_add_left h2 _)) hl.le
      rw [Real.norm_eq_abs]
      linarith [mul_add (2 * (l : ℝ) + 1) (b l) ‖f l‖]
  have := tendsto_tsum_of_dominated_convergence hBs h0 hev
  simpa using this

namespace LongTail

variable (L : LongTail)

/-- The scattered part of the wave `l`, without the outgoing wave: `i^l e^{-ikr}(u_l/(A - iB) - ŝ_l)/k`. -/
noncomputable def scatteredPart (l : ℕ) (k r : ℝ) : ℂ :=
  Complex.I ^ l * Complex.exp (-(Complex.I * (k * r : ℝ))) *
    (L.radial l k r / L.farFactor l k - freeS l (k * r)) / k

variable {L} {D R k : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
include hR hD hk

/-- Far away the scattered part is the partial amplitude `f_l`. -/
theorem tendsto_scatteredPart (l : ℕ) :
    Tendsto (L.scatteredPart l k) atTop (𝓝 (L.partialAmplitude l k)) := by
  have hZ := farFactor_ne_zero hR hD hk l
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkr : Tendsto (fun r => k * r) atTop atTop := tendsto_id.const_mul_atTop hk
  have h1 := (tendsto_outgoing l).comp hkr
  have h2 : Tendsto (fun r => Complex.I ^ l * Complex.exp (-(Complex.I * (k * r : ℝ))) *
      ((L.radial l k r - (L.farSin l k * freeS l (k * r) + L.farCos l k * freeC l (k * r)) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hn := (tendsto_radial_sub hR hD hk l).norm
    rw [norm_zero] at hn
    refine squeeze_zero_norm (fun r => le_of_eq ?_) hn
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_exp_neg, one_mul,
      Complex.norm_real]
  have h3 := ((h1.const_mul ((L.farCos l k : ℂ) / L.farFactor l k)).add
    (h2.div_const (L.farFactor l k))).div_const (k : ℂ)
  simp only [mul_one, zero_div, add_zero] at h3
  have e : (L.farCos l k : ℂ) / L.farFactor l k / k = L.partialAmplitude l k := by
    rw [partialAmplitude, farFactor]
    push_cast
    field_simp
  rw [e] at h3
  refine h3.congr fun r => ?_
  simp only [scatteredPart, Function.comp]
  have e2 : (L.farFactor l k : ℂ) = L.farSin l k - Complex.I * L.farCos l k := rfl
  push_cast
  field_simp
  rw [e2]
  ring

/-- **One summable bound for the scattered parts**, at all distances from `r₁` on. -/
lemma exists_scatteredPart_bound {r₁ : ℝ} (hr₁ : L.core < r₁) : ∃ K, 0 ≤ K ∧
    ∀ᶠ l : ℕ in atTop, ∀ r, r₁ ≤ r → ‖L.scatteredPart l k r‖ ≤ K * (((l : ℝ) + 1) ^ 3)⁻¹ := by
  obtain ⟨D', hD'⟩ := exists_tail_const hR hD
  obtain ⟨K, hK0, hK⟩ := exists_free_dist hD' hk hr₁
  refine ⟨2 * K / k, by positivity, ?_⟩
  filter_upwards [hK] with l hl r hr
  obtain ⟨h1, h2⟩ := hl r hr
  have hn := farNorm_pos hR hD hk l
  have hZ := farFactor_ne_zero hR hD hk l
  have e : (L.radial l k r / L.farFactor l k - freeS l (k * r) : ℂ) =
      (((L.radial l k r - L.farSin l k * freeS l (k * r) : ℝ) : ℂ) +
        Complex.I * ((L.farCos l k * freeS l (k * r) : ℝ) : ℂ)) / L.farFactor l k := by
    field_simp
    rw [farFactor]
    push_cast
    ring
  rw [scatteredPart, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    norm_exp_neg, one_mul, e, norm_div, norm_farFactor, Complex.norm_real, Real.norm_of_nonneg hk.le]
  have h3 : ‖((L.radial l k r - L.farSin l k * freeS l (k * r) : ℝ) : ℂ) +
      Complex.I * ((L.farCos l k * freeS l (k * r) : ℝ) : ℂ)‖ ≤
      2 * K * (((l : ℝ) + 1) ^ 3)⁻¹ * L.farNorm l k := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith
  calc _ ≤ 2 * K * (((l : ℝ) + 1) ^ 3)⁻¹ * L.farNorm l k / L.farNorm l k / k := by gcongr
    _ = _ := by field_simp

omit hR hD hk in
private lemma summable_weight (K : ℝ) :
    Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (K * (((l : ℝ) + 1) ^ 3)⁻¹) := by
  have h3 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
  refine .of_norm_bounded (h3.mul_left (2 * |K|)) fun l => ?_
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rw [norm_mul, norm_mul, Real.norm_eq_abs K, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (l : ℝ) + 1),
    Real.norm_of_nonneg (by positivity : 0 ≤ (((l : ℝ) + 1) ^ 3)⁻¹)]
  push_cast
  calc (2 * (l : ℝ) + 1) * (|K| * (((l : ℝ) + 1) ^ 3)⁻¹)
      ≤ (2 * (l + 1)) * (|K| * (((l : ℝ) + 1) ^ 3)⁻¹) := by gcongr; linarith
    _ = _ := by field_simp

/-- **The partial amplitudes have a convergent sum** with the weight `2l + 1`, at any energy. -/
theorem summable_partialAmplitude :
    Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖L.partialAmplitude l k‖ := by
  obtain ⟨K, -, hK⟩ := exists_scatteredPart_bound hR hD hk hR
  refine .of_norm_bounded_eventually_nat (summable_weight K) ?_
  filter_upwards [hK] with l hl
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  refine le_of_tendsto (tendsto_scatteredPart hR hD hk l).norm ?_
  filter_upwards [eventually_ge_atTop R] with r hr using hl r hr

lemma summable_scatteredPart {r : ℝ} (hr : L.core < r) :
    Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖L.scatteredPart l k r‖ := by
  obtain ⟨K, -, hK⟩ := exists_scatteredPart_bound hR hD hk hr
  refine .of_norm_bounded_eventually_nat (summable_weight K) ?_
  filter_upwards [hK] with l hl
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact hl r le_rfl

/-- All scattered parts together approach the amplitudes. -/
theorem tendsto_tsum_scatteredPart : Tendsto (fun r => ∑' l : ℕ, (2 * (l : ℝ) + 1) *
    ‖L.scatteredPart l k r - L.partialAmplitude l k‖) atTop (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := exists_scatteredPart_bound hR hD hk hR
  obtain ⟨N, hN⟩ := eventually_atTop.1 hK
  exact tendsto_tsum_weight (fun l => tendsto_scatteredPart hR hD hk l) (summable_weight K) hN
    (summable_partialAmplitude hR hD hk)

variable {e : Space3} (he : ‖e‖ = 1)
include he

/-- **The series is the plane wave plus the scattered parts**, at every distance from the core on. -/
theorem waveInSpace_eq {r : ℝ} (hr : L.core < r) (n : Direction) :
    r * Complex.exp (-(Complex.I * (k * r : ℝ))) * (L.waveInSpace k e (r • (n : Space3)) -
      Complex.exp (Complex.I * (k * r * inner ℝ e (n : Space3) : ℝ))) =
      ∑' l : ℕ, (2 * l + 1) * L.scatteredPart l k r * (legendre l (inner ℝ (n : Space3) e) : ℝ) := by
  have hr0 := L.core_nonneg.trans_lt hr
  have hkr : 0 < k * r := by positivity
  have hn : ‖(n : Space3)‖ = 1 := by simp
  have hx : ‖r • (n : Space3)‖ = r := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr0.le]
  have hcos : cosAngle e (r • (n : Space3)) = inner ℝ (n : Space3) e := by
    rw [cosAngle, hx, inner_smul_right, real_inner_comm]
    field_simp
  have ht : |inner ℝ (n : Space3) e| ≤ 1 := by
    rw [← hcos]; exact abs_cosAngle_le he _
  have hpl := hasSum_planeWave ht hkr
  -- the terms with the scattered parts are summable
  have hs : Summable fun l : ℕ => (2 * l + 1) * L.scatteredPart l k r *
      (legendre l (inner ℝ (n : Space3) e) : ℝ) := by
    refine .of_norm_bounded (summable_scatteredPart hR hD hk hr) fun l => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show (2 * (l : ℂ) + 1) =
      ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_legendre_le_one l ht)
  set E := Complex.exp (-(Complex.I * (k * r : ℝ))) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hterm : ∀ l, L.spaceTerm k e l (r • (n : Space3)) = planeTerm (inner ℝ (n : Space3) e) l (k * r) +
      (r * E)⁻¹ * ((2 * l + 1) * L.scatteredPart l k r * (legendre l (inner ℝ (n : Space3) e) : ℝ)) := by
    intro l
    have hZ := farFactor_ne_zero hR hD hk l
    rw [spaceTerm, planeTerm, hx, hcos, scatteredPart, sphBessel, ← hE]
    push_cast
    field_simp
    ring
  have hsum := hpl.add (hs.hasSum.mul_left ((r * E)⁻¹))
  rw [waveInSpace, tsum_congr hterm, hsum.tsum_eq, real_inner_comm (n : Space3) e]
  field_simp
  ring

/-- **The sum of all partial waves is the scattering wave**: far away it is the plane wave plus
`f(n) e^{ikr}/r`, uniformly in the direction `n`, with `f` the amplitude of the whole potential. -/
theorem tendstoUniformly_waveInSpace : TendstoUniformly
    (fun (r : ℝ) (n : Direction) => r * Complex.exp (-(Complex.I * (k * r : ℝ))) *
      (L.waveInSpace k e (r • (n : Space3)) -
        Complex.exp (Complex.I * (k * r * inner ℝ e (n : Space3) : ℝ)))) (L.fullAmplitude k e) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [(tendsto_tsum_scatteredPart hR hD hk).eventually_lt_const hε, eventually_gt_atTop L.core]
    with r hr hrc n
  refine lt_of_le_of_lt ?_ hr
  have hr0 := L.core_nonneg.trans_lt hrc
  have hn : ‖(n : Space3)‖ = 1 := by simp
  have ht : |inner ℝ (n : Space3) e| ≤ 1 := by
    simpa [hn, he] using abs_real_inner_le_norm (n : Space3) e
  have hP := fun l => abs_legendre_le_one l ht
  have h2 : ∀ l : ℕ, ‖(2 * (l : ℂ) + 1)‖ = 2 * l + 1 := fun l => by
    rw [show (2 * (l : ℂ) + 1) = ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have s1 : Summable fun l : ℕ => (2 * l + 1) * L.scatteredPart l k r *
      (legendre l (inner ℝ (n : Space3) e) : ℝ) := by
    refine .of_norm_bounded (summable_scatteredPart hR hD hk hrc) fun l => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, h2]
    exact mul_le_of_le_one_right (by positivity) (hP l)
  have s2 : Summable fun l : ℕ => L.waveOf k e l n := by
    refine .of_norm_bounded (summable_partialAmplitude hR hD hk) fun l => ?_
    rw [waveOf, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, h2]
    exact mul_le_of_le_one_right (by positivity) (hP l)
  have s3 : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖L.scatteredPart l k r - L.partialAmplitude l k‖ := by
    refine .of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
      ((summable_scatteredPart hR hD hk hrc).add (summable_partialAmplitude hR hD hk))
    rw [← mul_add]
    gcongr
    exact norm_sub_le _ _
  rw [dist_comm, dist_eq_norm, waveInSpace_eq hR hD hk he hrc n, fullAmplitude, ← s1.tsum_sub s2]
  refine tsum_of_norm_bounded s3.hasSum fun l => ?_
  have e1 : (2 * (l : ℂ) + 1) * L.scatteredPart l k r * (legendre l (inner ℝ (n : Space3) e) : ℝ) -
      L.waveOf k e l n = (2 * l + 1) * (L.scatteredPart l k r - L.partialAmplitude l k) *
        (legendre l (inner ℝ (n : Space3) e) : ℝ) := by
    rw [waveOf]; ring
  rw [e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, h2]
  exact mul_le_of_le_one_right (by positivity) (hP l)

/-- The same in the usual words: `ψ = e^{ik·x} + f(n) e^{ikr}/r` with an error smaller than any
`ε/r`, in every direction at once. -/
theorem waveInSpace_far {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in atTop, ∀ n : Direction,
    ‖L.waveInSpace k e (r • (n : Space3)) - (Complex.exp (Complex.I * (inner ℝ (k • e) (r • (n : Space3)) : ℝ)) +
      L.fullAmplitude k e n * Complex.exp (Complex.I * (k * r : ℝ)) / r)‖ ≤ ε / r := by
  filter_upwards [Metric.tendstoUniformly_iff.1 (tendstoUniformly_waveInSpace hR hD hk he) ε hε,
    eventually_gt_atTop 0] with r hr hr0 n
  have h := (hr n).le
  rw [dist_comm, dist_eq_norm] at h
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hin : inner ℝ (k • e) (r • (n : Space3)) = k * r * inner ℝ e (n : Space3) := by
    rw [inner_smul_left, inner_smul_right]; simp; ring
  have hE : Complex.exp (Complex.I * (k * r : ℝ)) * Complex.exp (-(Complex.I * (k * r : ℝ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hE1 : ‖Complex.exp (Complex.I * (k * r : ℝ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have e1 : L.waveInSpace k e (r • (n : Space3)) -
      (Complex.exp (Complex.I * (inner ℝ (k • e) (r • (n : Space3)) : ℝ)) +
        L.fullAmplitude k e n * Complex.exp (Complex.I * (k * r : ℝ)) / r) =
      Complex.exp (Complex.I * (k * r : ℝ)) / r *
        (r * Complex.exp (-(Complex.I * (k * r : ℝ))) * (L.waveInSpace k e (r • (n : Space3)) -
          Complex.exp (Complex.I * (k * r * inner ℝ e (n : Space3) : ℝ))) - L.fullAmplitude k e n) := by
    rw [hin]
    field_simp
    linear_combination (-(L.waveInSpace k e (r • (n : Space3)) -
          Complex.exp (Complex.I * (k * r * inner ℝ e (n : Space3) : ℝ))) * r) * hE
  rw [e1, norm_mul, norm_div, hE1, Complex.norm_real, Real.norm_of_nonneg hr0.le, one_div,
    inv_mul_le_iff₀ hr0]
  calc _ ≤ ε := h
    _ = r * (ε / r) := by field_simp

end LongTail

/-! ## Two atoms -/

namespace LongTail

variable (L : LongTail)

/-- The potential `V(r) = ħ²U(r)/2m_r` between atoms of masses `m₁` and `m₂`. -/
noncomputable def speciesPotential (m₁ m₂ r : ℝ) : ℝ := ℏ ^ 2 / (2 * reducedMass m₁ m₂) * L.U r

/-- **The scattering wave of two atoms** with total momentum `ħK` and relative momentum `ħk e`. -/
noncomputable def pairWaveInSpace (m₁ m₂ : ℝ) (K e : Space3) (k : ℝ) (x₁ x₂ : Space3) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ K (centre m₁ m₂ x₁ x₂) : ℝ)) * L.waveInSpace k e (x₁ - x₂)

variable {L} {D R k : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
include hR hD hk

/-- **The Schrödinger equation of two atoms** holds for the sum of all partial waves, for any two
masses and at any energy:
`(-ħ²Δ₁/2m₁ - ħ²Δ₂/2m₂ + V)Ψ = (ħ²K²/2M + ħ²k²/2m_r)Ψ`. -/
theorem two_atom_equation {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (K : Space3) {e : Space3}
    (he : ‖e‖ = 1) {x₁ x₂ : Space3} (hx : x₁ ≠ x₂) (hcx : L.core < ‖x₁ - x₂‖)
    (hc : ContinuousAt L.U ‖x₁ - x₂‖) :
    -(ℏ ^ 2 / (2 * m₁) : ℝ) * (Δ fun y => L.pairWaveInSpace m₁ m₂ K e k y x₂) x₁ -
        (ℏ ^ 2 / (2 * m₂) : ℝ) * (Δ fun y => L.pairWaveInSpace m₁ m₂ K e k x₁ y) x₂ +
        L.speciesPotential m₁ m₂ ‖x₁ - x₂‖ * L.pairWaveInSpace m₁ m₂ K e k x₁ x₂ =
      (ℏ ^ 2 * ‖K‖ ^ 2 / (2 * (m₁ + m₂)) + ℏ ^ 2 * k ^ 2 / (2 * reducedMass m₁ m₂) : ℝ) *
        L.pairWaveInSpace m₁ m₂ K e k x₁ x₂ := by
  obtain ⟨hψ, hΔ⟩ := laplacian_waveInSpace hR hD hk he (sub_ne_zero.2 hx) hcx hc
  have hm := (reducedMass_pos h₁ h₂).ne'
  have hM := (add_pos h₁ h₂).ne'
  simp only [pairWaveInSpace]
  refine schroedinger_product (ħ := (ℏ : ℝ)) (V := L.speciesPotential m₁ m₂ ‖x₁ - x₂‖)
    (Ec := ℏ ^ 2 * ‖K‖ ^ 2 / (2 * (m₁ + m₂)))
    (Er := ℏ ^ 2 * k ^ 2 / (2 * reducedMass m₁ m₂))
    (χ := fun X : Space3 => Complex.exp (Complex.I * (inner ℝ K X : ℝ)))
    (ψ := L.waveInSpace k e) h₁ h₂ (laplacian_planeWave K _).1 hψ ?_ ?_
  · rw [(laplacian_planeWave K _).2, ← mul_assoc]
    congr 1
    push_cast
    ring
  · rw [hΔ, speciesPotential, coeff]
    have : (reducedMass m₁ m₂ : ℂ) ≠ 0 := by exact_mod_cast hm
    push_cast
    field_simp
    ring

end LongTail

/-! ## A finite range -/

namespace ShortRange

variable (S : ShortRange)

lemma cut_ofShortRange : (LongTail.ofShortRange S).cut S.range S.core_le = S := by
  have h : (fun r => if r ≤ S.range then S.U r else 0) = S.U := funext fun r => by
    split_ifs with h
    · rfl
    · exact (S.eq_zero r (not_le.1 h)).symm
  obtain ⟨U, core, range, bound, h1, h2, h3, h4⟩ := S
  simp only [LongTail.cut, LongTail.ofShortRange] at h ⊢
  congr

/-- For a finite range the tail is zero. -/
lemma tail_ofShortRange : ∀ r, S.range + 1 < r → |(LongTail.ofShortRange S).U r| ≤ 0 / r ^ 6 := by
  intro r hr
  rw [show (LongTail.ofShortRange S).U r = S.U r from rfl, S.eq_zero r (by linarith)]
  simp

lemma core_lt_ofShortRange : (LongTail.ofShortRange S).core < S.range + 1 :=
  S.core_le.trans_lt (lt_add_one _)

/-- The partial amplitudes are the same as before. -/
theorem partialAmplitude_ofShortRange {k : ℝ} (hk : 0 < k) (hc : S.core < S.range) (l : ℕ) :
    (LongTail.ofShortRange S).partialAmplitude l k = S.partialAmplitude l k := by
  set L := LongTail.ofShortRange S with hL
  have hT : TailWave L.U l k S.range (L.radial l k) (L.radialSlope l k) := L.tailWave l k hc
  have hR0 : 0 < S.range := S.core_nonneg.trans_lt hc
  have h1 := LongTail.tendsto_flow S.core_lt_ofShortRange S.tail_ofShortRange hk l
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop S.range] with r hr
  have h2 := hT.norm_flow_sub_le hk hR0 le_rfl hr (G := fun _ => 0) intervalIntegrable_const
    (fun s hs => by rw [show L.U s = S.U s from rfl, S.eq_zero s hs.1]; simp)
  simp only [intervalIntegral.integral_zero] at h2
  have h3 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  rw [h3, LongTail.flow_eq_cut (L := L) S.core_le l k, S.cut_ofShortRange]

theorem fullAmplitude_ofShortRange {k : ℝ} (hk : 0 < k) (hc : S.core < S.range) (e : Space3) :
    (LongTail.ofShortRange S).fullAmplitude k e = S.fullAmplitude k e := by
  funext n
  refine tsum_congr fun l => ?_
  rw [LongTail.waveOf, waveOf, S.partialAmplitude_ofShortRange hk hc]

/-- The scattering wave in space for a potential of finite range. -/
noncomputable def waveInSpace (k : ℝ) (e x : Space3) : ℂ := (LongTail.ofShortRange S).waveInSpace k e x

variable {k : ℝ} (hk : 0 < k) {e : Space3} (he : ‖e‖ = 1)
include hk he

/-- **For a finite range the series solves the equation in space**, at any energy and for any depth. -/
theorem laplacian_waveInSpace {x : Space3} (hx : x ≠ 0) (hcx : S.core < ‖x‖)
    (hc : ContinuousAt S.U ‖x‖) : TwiceDiffAt (S.waveInSpace k e) x ∧
      (Δ (S.waveInSpace k e)) x = (S.coeff k ‖x‖ : ℝ) * S.waveInSpace k e x :=
  LongTail.laplacian_waveInSpace S.core_lt_ofShortRange S.tail_ofShortRange hk he hx hcx hc

/-- **For a finite range the series is the scattering wave** with the amplitude `fullAmplitude`. -/
theorem waveInSpace_far (hcR : S.core < S.range) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ n : Direction, ‖S.waveInSpace k e (r • (n : Space3)) -
      (Complex.exp (Complex.I * (inner ℝ (k • e) (r • (n : Space3)) : ℝ)) +
        S.fullAmplitude k e n * Complex.exp (Complex.I * (k * r : ℝ)) / r)‖ ≤ ε / r := by
  rw [← S.fullAmplitude_ofShortRange hk hcR e]
  exact LongTail.waveInSpace_far S.core_lt_ofShortRange S.tail_ofShortRange hk he hε

end ShortRange

end PhyslibColdAtoms.Scattering
