/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.MissedApart
import PhyslibColdAtoms.Scattering.LadderMotion

/-!
# How fast the place of an atom follows from its momentum

## Overview

After a long flight of the time `T` an atom with the momentum `κ` is at the place `x = u(κ) T`, so a laser beam with the profile `g(x/T)` acts on it with the strength `g(u(κ))`. `PlaceOfMomentum` proves this as a
limit. This file bounds the error for a given `T`.

A beam is a sum of plane waves `e^{i⟨η, x⟩}`. In the momenta such a wave is a shift by `η/T`, so the error is how much the wave of the atom changes over the momentum `η/T`, plus the second order of the kinetic energy.
Both fall like `1/T`. Real lasers don't make atoms, so the errors during a pulse add up in proportion to its duration and don't grow exponentially.

## Key results

* `Steady T lam f` : the wave `f` changes by at most `lam (1 + |η|)` when the momentum changes by `η/T`.
* `Spread v V f` : the velocities `v` of the wave have at most the size `V` in the mean square.
* `WaveSum g m n` : the beam `g` is a sum of plane waves, with bounds `m` and `n` for the first and the second moment of their weights.
* `norm_placeGap_le_rate` : **the error of the place**, `m (lam + b V/T) + n r ‖f‖/T`.
* `Lasers.Moves.branches_le` : the same for a whole pulse, with an atom that may be at several places.
* `two_pulses_le` : **two pulses with a flight of the time `t` before each of them**, against the sum over the paths.

## Hypotheses

Finitely many momentum states with energies of the second order in the momentum. The pulses are shorter than the flight. The matrices of the pulses have entries of at most `1` and a bounded slope in the momentum (`Sloped`), which
`PulseSlope` proves for two states.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-! ## A. Packets that hardly change over a small momentum -/

/-- **How much a packet changes** when the momentum changes by `η/T`: at most `lam` times `1 + |η|`. For an amplitude with a slope, `lam` falls as `1/T`. For one that is cut off at
sharp edges it falls as `1/√T`. -/
def Steady (T lam : ℝ) (f : Packet S) : Prop := ∀ η : S, ‖shift (T⁻¹ • η) f - f‖ ≤ lam * (1 + ‖η‖)

/-- **How fast the atoms of a packet are**: the velocities `v`, weighted with the packet, have at most the size `V` in the mean square. -/
def Spread (v : S → S) (V : ℝ) (f : Packet S) : Prop := ∃ h : Packet S, ‖h‖ ≤ V ∧ ∀ᵐ κ, ‖v κ‖ * ‖f κ‖ ≤ ‖h κ‖

lemma Steady.nonneg {T lam : ℝ} {f : Packet S} (h : Steady T lam f) : 0 ≤ lam := by
  have := (norm_nonneg _).trans (h 0)
  simpa using this

lemma Spread.nonneg {v : S → S} {V : ℝ} {f : Packet S} (h : Spread v V f) : 0 ≤ V := by
  obtain ⟨h, h1, -⟩ := h; exact (norm_nonneg _).trans h1

lemma shift_sub (a : S) (f g : Packet S) : shift a (f - g) = shift a f - shift a g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shift_of_ae a (Lp.coeFn_sub f g), Lp.coeFn_sub (shift a f) (shift a g), coeFn_shift a f, coeFn_shift a g] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]

/-- A factor with a slope `ℓ` and a size of at most `1`. -/
lemma Steady.mult {T lam ℓ : ℝ} (hT : 0 < T) (hℓ : 0 ≤ ℓ) {f : Packet S} (h : Steady T lam f) {m : S → ℂ} (mm : Measurable m) (m1 : ∀ x, ‖m x‖ ≤ 1)
    (hm : ∀ x y, ‖m x - m y‖ ≤ ℓ * ‖x - y‖) : Steady T (lam + ℓ * ‖f‖ / T) (mult m f) := fun η => by
  have t : Tame m := ⟨mm, 1, m1⟩
  have t' : Tame fun x => m (x - T⁻¹ • η) := ⟨mm.comp (by fun_prop), 1, fun _ => m1 _⟩
  have e : shift (T⁻¹ • η) (Scattering.mult m f) - Scattering.mult m f = Scattering.mult (fun x => m (x - T⁻¹ • η)) (shift (T⁻¹ • η) f - f) +
      Scattering.mult (fun x => m (x - T⁻¹ • η) - m x) f := by
    rw [shift_mult t, map_sub, ← mult_sub_mult t' t]; abel
  rw [e]
  have h2 := norm_mult_le (m := fun x => m (x - T⁻¹ • η)) t'.meas (C := 1) (fun x => m1 _) (shift (T⁻¹ • η) f - f)
  have h3 := norm_mult_le (t'.sub t).meas (C := ℓ * (T⁻¹ * ‖η‖)) (fun x => by
    refine (hm _ _).trans_eq ?_
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]) f
  have h4 := h η
  have l0 : 0 ≤ ℓ * ‖f‖ / T := by positivity
  refine (norm_add_le _ _).trans ?_
  have e2 : ℓ * (T⁻¹ * ‖η‖) * ‖f‖ = ℓ * ‖f‖ / T * ‖η‖ := by rw [div_eq_mul_inv]; ring
  rw [e2] at h3
  linarith

lemma Spread.mult {v : S → S} {V : ℝ} {f : Packet S} (h : Spread v V f) {m : S → ℂ} (mm : Measurable m) (m1 : ∀ x, ‖m x‖ ≤ 1) : Spread v V (mult m f) := by
  obtain ⟨g, g1, g2⟩ := h
  refine ⟨g, g1, ?_⟩
  filter_upwards [g2, coeFn_mult ⟨mm, 1, m1⟩ f] with κ a b
  refine le_trans ?_ a
  rw [b, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (m1 κ)) (norm_nonneg _)

/-- A factor that is small for slow atoms. -/
lemma norm_mult_le_spread {v : S → S} {V : ℝ} {f : Packet S} (h : Spread v V f) {m : S → ℂ} (t : Tame m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∀ κ, ‖m κ‖ ≤ a + b * ‖v κ‖) : ‖mult m f‖ ≤ a * ‖f‖ + b * V := by
  obtain ⟨g, g1, g2⟩ := h
  obtain ⟨f', hf'⟩ : ∃ f' : Lp ℝ 2 (volume : Measure S), f' = (Lp.memLp f).norm.toLp := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : Lp ℝ 2 (volume : Measure S), g' = (Lp.memLp g).norm.toLp := ⟨_, rfl⟩
  have cf : f' =ᵐ[volume] fun x => ‖f x‖ := by rw [hf']; exact (Lp.memLp f).norm.coeFn_toLp
  have cg : g' =ᵐ[volume] fun x => ‖g x‖ := by rw [hg']; exact (Lp.memLp g).norm.coeFn_toLp
  have nf : ‖f'‖ ≤ ‖f‖ := Lp.norm_le_norm_of_ae_le (cf.mono fun x hx => by rw [hx, norm_norm])
  have ng : ‖g'‖ ≤ ‖g‖ := Lp.norm_le_norm_of_ae_le (cg.mono fun x hx => by rw [hx, norm_norm])
  have k : ‖mult m f‖ ≤ ‖a • f' + b • g'‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_mult t f, cf, cg, g2, Lp.coeFn_add (a • f') (b • g'), Lp.coeFn_smul a f', Lp.coeFn_smul b g'] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h5, Pi.add_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h2, h3, norm_mul, smul_eq_mul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (a + b * ‖v x‖) * ‖f x‖ := mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _)
      _ = a * ‖f x‖ + b * (‖v x‖ * ‖f x‖) := by ring
      _ ≤ _ := by gcongr
  refine k.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  gcongr
  exact ng.trans g1

/-! ## B. A plane wave in the place -/

lemma norm_ph_sub_le (x y : ℝ) : ‖ph x - ph y‖ ≤ |x - y| := by
  have e : ph x - ph y = ph y * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ph, ph, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e, norm_mul, norm_ph, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {u v : S → S} {θ : S → ℝ}

/-- **A plane wave in the place moves the packet in momentum.** The phase `θ` then changes by nearly `⟨η, u⟩`, and the packet by little. -/
lemma norm_placeGap_planeWave_le (mθ : Measurable θ) (mu : Measurable u) {T a b lam V : ℝ} {η : S} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : ∀ κ, |θ κ - θ (κ - T⁻¹ • η) - ⟪η, u κ⟫_ℝ| ≤ a + b * ‖v κ‖) {f : Packet S} (hf : Steady T lam f) (hv : Spread v V f) :
    ‖placeGap (fun x => ph ⟪η, x⟫_ℝ) u T θ f‖ ≤ lam * (1 + ‖η‖) + (a * ‖f‖ + b * V) := by
  have t : Tame fun κ => ph (-θ κ) := tame_ph_neg mθ
  have t2 : Tame fun κ => ph (-θ (κ - T⁻¹ • η)) := tame_ph_neg (θ := fun κ => θ (κ - T⁻¹ • η)) (mθ.comp (by fun_prop))
  have t3 : Tame fun κ => ph ⟪η, u κ⟫_ℝ := tame_ph (by fun_prop)
  have e1 : (fun y : S => ph ⟪η, (2 * Real.pi / T) • y⟫_ℝ) = fun y => ph (2 * Real.pi * ⟪T⁻¹ • η, y⟫_ℝ) := by
    funext y; rw [inner_smul_right, real_inner_smul_left]; congr 1; ring
  have e2 : placeGap (fun x => ph ⟪η, x⟫_ℝ) u T θ f = mult (fun κ => ph (-θ (κ - T⁻¹ • η))) (shift (T⁻¹ • η) f - f) +
      mult (fun κ => ph (-θ (κ - T⁻¹ • η)) - ph (-θ κ) * ph ⟪η, u κ⟫_ℝ) f := by
    rw [placeGap_apply, atPlace_apply, e1, ← inSpace_shift, LinearIsometryEquiv.symm_apply_apply, shift_mult t, mult_mult t t3, map_sub, ← mult_sub_mult t2 (t.mul t3)]
    abel
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mult_ph (θ := fun κ => -θ (κ - T⁻¹ • η)) (mθ.comp (by fun_prop)).neg]; exact hf η
  · refine norm_mult_le_spread hv (t2.sub (t.mul t3)) ha hb fun κ => ?_
    rw [← ph_add]
    refine (norm_ph_sub_le _ _).trans ((le_of_eq ?_).trans (hθ κ))
    congr 1; ring

/-! ## C. A beam as a sum of plane waves -/

/-- **A beam as a sum of plane waves** `e^{i⟨η, x⟩}` with the weights `G`. `m` bounds the sum of `|G|(1 + |η|)`, and `n` the one of `|G||η|²`. A wide beam needs only small `η`. -/
def WaveSum (g : S → ℂ) (m n : ℝ) : Prop := ∃ (μ : Measure S) (G : S → ℂ), SFinite μ ∧ Integrable G μ ∧ Integrable (fun η => ‖G η‖ * (1 + ‖η‖)) μ ∧
  Integrable (fun η => ‖G η‖ * ‖η‖ ^ 2) μ ∧ ∫ η, ‖G η‖ * (1 + ‖η‖) ∂μ ≤ m ∧ ∫ η, ‖G η‖ * ‖η‖ ^ 2 ∂μ ≤ n ∧ ∀ x, g x = ∫ η, G η * ph ⟪η, x⟫_ℝ ∂μ

omit [FiniteDimensional ℝ S] [BorelSpace S] in
lemma WaveSum.zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) : WaveSum (fun _ : S => (0 : ℂ)) m n :=
  ⟨0, fun _ => 0, inferInstance, by simp, by simp, by simp, by simpa using hm, by simpa using hn, fun x => by simp⟩

/-- The sums in the other order. -/
lemma integral_waves {μ : Measure S} [SFinite μ] {G : S → ℂ} (hG : Integrable G μ) {K : S → S} (mK : Measurable K) {q : S → ℂ} (hq : Integrable q) :
    Integrable (fun η => G η * ∫ y, ph ⟪η, K y⟫_ℝ * q y) μ ∧ ∫ y, (∫ η, G η * ph ⟪η, K y⟫_ℝ ∂μ) * q y = ∫ η, G η * (∫ y, ph ⟪η, K y⟫_ℝ * q y) ∂μ := by
  have ip : Integrable (Function.uncurry fun η y => G η * (ph ⟪η, K y⟫_ℝ * q y)) (μ.prod volume) := by
    have k := hG.mul_prod hq
    have c : Measurable fun z : S × S => ph ⟪z.1, K z.2⟫_ℝ := by unfold ph; fun_prop
    refine (k.bdd_mul (c := 1) c.aestronglyMeasurable (ae_of_all _ fun z => (norm_ph _).le)).congr (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry]; ring
  have e : ∀ η, G η * ∫ y, ph ⟪η, K y⟫_ℝ * q y = ∫ y, G η * (ph ⟪η, K y⟫_ℝ * q y) := fun η => (integral_const_mul _ _).symm
  refine ⟨ip.integral_prod_left.congr (ae_of_all _ fun η => (e η).symm), ?_⟩
  rw [integral_congr_ae (μ := μ) (ae_of_all μ e), integral_integral_swap ip]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun η => by ring)

/-- **How far the place is from the one given by the momentum**: the rate. `θ` is the phase of the packet, which changes by nearly `⟨η, u⟩` when the momentum changes by `η/T`. -/
theorem norm_placeGap_le_rate {g : S → ℂ} (tg : Tame g) {m n : ℝ} (hg : WaveSum g m n) (mθ : Measurable θ) (mu : Measurable u) {T r b lam V : ℝ} (hT : 0 < T) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hθ : ∀ η κ, |θ κ - θ (κ - T⁻¹ • η) - ⟪η, u κ⟫_ℝ| ≤ (r * ‖η‖ ^ 2 + b * ‖η‖ * ‖v κ‖) / T) {f : Packet S} (hf : Steady T lam f) (hv : Spread v V f) :
    ‖placeGap g u T θ f‖ ≤ m * (lam + b * V / T) + n * (r * ‖f‖ / T) := by
  obtain ⟨μ, G, sf, iG, i1, i2, h1, h2, rep⟩ := hg
  have V0 := hv.nonneg
  have l0 := hf.nonneg
  have t : Tame fun κ => ph (-θ κ) := tame_ph_neg mθ
  have one : ∀ η, ‖placeGap (fun x => ph ⟪η, x⟫_ℝ) u T θ f‖ ≤ (1 + ‖η‖) * (lam + b * V / T) + ‖η‖ ^ 2 * (r * ‖f‖ / T) := fun η => by
    have k := norm_placeGap_planeWave_le (v := v) mθ mu (T := T) (a := r * ‖η‖ ^ 2 / T) (b := b * ‖η‖ / T) (η := η) (by positivity) (by positivity)
      (fun κ => (hθ η κ).trans_eq (by ring)) hf hv
    have : 0 ≤ b * V / T := by positivity
    refine k.trans ?_
    have e : lam * (1 + ‖η‖) + (r * ‖η‖ ^ 2 / T * ‖f‖ + b * ‖η‖ / T * V) = (1 + ‖η‖) * (lam + b * V / T) + ‖η‖ ^ 2 * (r * ‖f‖ / T) - b * V / T := by ring
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = placeGap g u T θ f := ⟨_, rfl⟩
  have tη : ∀ η : S, Tame fun x : S => ph ⟪η, x⟫_ℝ := fun η => tame_ph (by fun_prop)
  have q1 : Integrable fun y => conj (inSpace w y) * inSpace (mult (fun κ => ph (-θ κ)) f) y := (L2.integrable_inner (𝕜 := ℂ) (inSpace w)
    (inSpace (mult (fun κ => ph (-θ κ)) f))).congr (ae_of_all _ fun y => by simp [mul_comm])
  have q2 : Integrable fun y => conj (mult (fun κ => conj (ph (-θ κ))) w y) * f y :=
    (L2.integrable_inner (𝕜 := ℂ) (mult (fun κ => conj (ph (-θ κ))) w) f).congr (ae_of_all _ fun y => by simp [mul_comm])
  obtain ⟨j1, k1⟩ := integral_waves iG (K := fun y => (2 * Real.pi / T) • y) (by fun_prop) q1
  obtain ⟨j2, k2⟩ := integral_waves iG mu q2
  have gen : ∀ g' : S → ℂ, Tame g' → ⟪w, placeGap g' u T θ f⟫_ℂ = (∫ y, g' ((2 * Real.pi / T) • y) * (conj (inSpace w y) * inSpace (mult (fun κ => ph (-θ κ)) f) y)) -
      ∫ y, g' (u y) * (conj (mult (fun κ => conj (ph (-θ κ))) w y) * f y) := fun g' tg' => by
    rw [placeGap_apply, inner_sub_right, inner_atPlace tg', ← inner_mult (tg'.comp mu), inner_mult_left t.conj]
    simp only [Complex.conj_conj]
  have e : ⟪w, w⟫_ℂ = ∫ η, G η * ⟪w, placeGap (fun x => ph ⟪η, x⟫_ℝ) u T θ f⟫_ℂ ∂μ := by
    have e1 := gen g tg
    rw [← hw] at e1
    rw [e1]
    simp only [rep, gen _ (tη _), mul_sub]
    rw [k1, k2, integral_sub j1 j2]
  have k : ‖w‖ * ‖w‖ ≤ (m * (lam + b * V / T) + n * (r * ‖f‖ / T)) * ‖w‖ := by
    have n1 : ‖⟪w, w⟫_ℂ‖ = ‖w‖ * ‖w‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [← n1, e]
    calc _ ≤ ∫ η, (‖G η‖ * (1 + ‖η‖) * (lam + b * V / T) + ‖G η‖ * ‖η‖ ^ 2 * (r * ‖f‖ / T)) * ‖w‖ ∂μ := by
          refine norm_integral_le_of_norm_le (((i1.mul_const _).add (i2.mul_const _)).mul_const _) (ae_of_all _ fun η => ?_)
          rw [norm_mul]
          calc _ ≤ ‖G η‖ * (‖w‖ * ((1 + ‖η‖) * (lam + b * V / T) + ‖η‖ ^ 2 * (r * ‖f‖ / T))) :=
                mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (one η) (norm_nonneg _))) (norm_nonneg _)
            _ = _ := by ring
      _ = ((∫ η, ‖G η‖ * (1 + ‖η‖) ∂μ) * (lam + b * V / T) + (∫ η, ‖G η‖ * ‖η‖ ^ 2 ∂μ) * (r * ‖f‖ / T)) * ‖w‖ := by
          rw [integral_mul_const, integral_add (i1.mul_const _) (i2.mul_const _), integral_mul_const, integral_mul_const]
      _ ≤ _ := by gcongr
  rw [← hw]
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]
    have m0 : 0 ≤ m := (integral_nonneg fun η => by positivity).trans h1
    have n0 : 0 ≤ n := (integral_nonneg fun η => by positivity).trans h2
    positivity
  · exact le_of_mul_le_mul_right k h0

/-! ## D. A pulse without Grönwall's lemma -/

variable {ι : Type*} [Fintype ι] {β : Type*} [Fintype β]

lemma Steady.mono {T lam lam' : ℝ} {f : Packet S} (h : Steady T lam f) (hl : lam ≤ lam') : Steady T lam' f := fun η =>
  (h η).trans (mul_le_mul_of_nonneg_right hl (by positivity))

omit [FiniteDimensional ℝ S] [BorelSpace S] [Fintype ι] in
/-- **The velocities of an atom** in its states, with a bound `r` of what the second order of the energy adds. -/
structure Lasers.Slopes (L : Lasers ι S) (v : ι → S → S) (r : ℝ) : Prop where
  meas : ∀ i, Measurable (v i)
  slope : ∀ i η κ, |L.energy i κ - L.energy i (κ - η) - ⟪η, v i κ⟫_ℝ| ≤ r * ‖η‖ ^ 2

lemma placeGap_phase {g : S → ℂ} (tg : Tame g) {u : S → S} (mu : Measurable u) (T : ℝ) {θ θ' : S → ℝ} (mθ : Measurable θ) (mθ' : Measurable θ') (f : Packet S) :
    ‖placeGap g u T θ (mult (fun κ => ph (-θ' κ)) f)‖ = ‖placeGap g u T (fun κ => θ κ + θ' κ) f‖ := by
  have t1 := tame_ph_neg mθ
  have t2 := tame_ph_neg mθ'
  have t3 : Tame fun κ => g (u κ) := tg.comp mu
  have t4 : Tame fun κ => ph (-(θ κ + θ' κ)) := tame_ph_neg (mθ.add mθ')
  congr 1
  rw [placeGap_apply, placeGap_apply, mult_mult t1 t2, mult_mult t3 t2, mult_mult t1 (t3.mul t2), mult_mult t4 t3]
  have e : ∀ κ, ph (-(θ κ + θ' κ)) = ph (-θ κ) * ph (-θ' κ) := fun κ => by rw [← ph_add]; congr 1; ring
  have e1 : (fun κ => ph (-(θ κ + θ' κ))) = fun κ => ph (-θ κ) * ph (-θ' κ) := funext e
  have e2 : (fun κ => ph (-(θ κ + θ' κ)) * g (u κ)) = fun κ => ph (-θ κ) * (g (u κ) * ph (-θ' κ)) := funext fun κ => by rw [e]; ring
  rw [e1, e2]

lemma sizeOf₂_le_of_forall {e : ι → Packet S} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖e i‖ ≤ c) : sizeOf₂ e ≤ Real.sqrt (Fintype.card ι) * c := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_card_nsmul _ _ (c ^ 2) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_univ]

/-- What the lasers and the packets have to be like for a rate: `a` is the sum of all strengths that act on one state, the beams are sums of plane waves, and `r` is the second order
of the energies. -/
structure Lasers.Rated (L : Lasers ι S) (v : ι → S → S) (a m n r : ℝ) : Prop where
  row : ∀ i s, ∑ k, ‖L.strength i k s‖ ≤ a
  waves : ∀ i k, WaveSum (L.profile i k) m n
  slopes : L.Slopes v r
  r_nonneg : 0 ≤ r

/-- The matrices of a pulse have entries of at most `1`, with a slope of at most `ℓ` in the momentum. -/
structure Sloped (W : ℝ → S → Matrix ι ι ℂ) (s₀ s₁ ℓ : ℝ) : Prop where
  le_one : ∀ s ∈ Icc s₀ s₁, ∀ κ i j, ‖W s κ i j‖ ≤ 1
  slope : ∀ s ∈ Icc s₀ s₁, ∀ κ κ' i j, ‖W s κ i j - W s κ' i j‖ ≤ ℓ * ‖κ - κ'‖
  nonneg : 0 ≤ ℓ

/-- **How well the momentum gives the place** in the residual of the equation of motion, for a flight `T`: `lam` says how much the packets change over a momentum `1/T`,
`ℓ` is the slope of the pulse, `N` the size of the packets, `V` their velocity in the mean square and `τ` the time during which they fly within the pulses. -/
noncomputable def placeRate (m n r N V τ ℓ T lam : ℝ) : ℝ := m * (lam + (ℓ * N + τ * V) / T) + n * (2 * r * N / T)

section Rate

variable [DecidableEq ι] {L : Lasers ι S} {A B : ℝ} {v : ι → S → S} {a m n r : ℝ}

/-- **A pulse after a flight of the time `T`**, with the rate at which the places follow from the momenta. The atom may be at several places `b`, each with the packet `x b` in the state `j b`.
The error grows only in proportion to the time, since real lasers don't make atoms. -/
theorem Lasers.Moves.branches_le (hL : L.Regular A B) (hA : 0 ≤ A) (hH : L.Hermitian) (hR : L.Rated v a m n r) {T τ : ℝ} (hT : 0 < T) (hτ : τ ≤ T) {Θ : β → S → ℝ}
    (cΘ : ∀ b, Measurable (Θ b)) {u : β → S → S} (cu : ∀ b, Measurable (u b)) (hΘ : ∀ b η κ, |Θ b κ - Θ b (κ - T⁻¹ • η) - ⟪η, u b κ⟫_ℝ| ≤ r * ‖η‖ ^ 2 / T) {s₀ s₁ : ℝ}
    (hs : ∀ s ∈ Icc s₀ s₁, |s| ≤ τ) {W : β → ℝ → S → Matrix ι ι ℂ} (hW : ∀ b, L.Turns (u b) s₀ s₁ (W b)) {ℓ : ℝ} (gW : ∀ b, Sloped (W b) s₀ s₁ ℓ) {j : β → ι} {x : β → Packet S}
    {N lam V : ℝ} (hN : ∀ b, ‖x b‖ ≤ N) (hx : ∀ b, Steady T lam (x b)) (hV : ∀ b k, Spread (v k) V (x b)) {y : ℝ → ι → Packet S} (hy : L.Moves T s₀ s₁ y) {s : ℝ}
    (h : s ∈ Icc s₀ s₁) :
    sizeOf₂ (y s - branchSum Θ fun b => turned (W b s) (Pi.single (j b) (x b))) ≤ sizeOf₂ (y s₀ - branchSum Θ fun b => turned (W b s₀) (Pi.single (j b) (x b))) +
      (s - s₀) * (Real.sqrt (Fintype.card ι) * (Fintype.card β * (a * placeRate m n r N V τ ℓ T lam))) := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b₀⟩⟩
  · have z : ∀ s, (branchSum Θ fun b => turned (W b s) (Pi.single (j b) (x b)) : ι → Packet S) = 0 := fun s => by funext i; simp [branchSum]
    simpa [z] using hy.sizeOf₂_le hL hH h
  have m0 : ∀ i k : ι, 0 ≤ m ∧ 0 ≤ n := fun i k => by
    obtain ⟨μ, G, -, -, -, -, h1, h2, -⟩ := hR.waves i k
    exact ⟨(integral_nonneg fun η => by positivity).trans h1, (integral_nonneg fun η => by positivity).trans h2⟩
  obtain ⟨m0, n0⟩ := m0 (j b₀) (j b₀)
  have a0 : 0 ≤ a := (Finset.sum_nonneg fun k _ => norm_nonneg _).trans (hR.row (j b₀) 0)
  have r0 := hR.r_nonneg
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN b₀)
  have V0 := (hV b₀ (j b₀)).nonneg
  have l0 := (hx b₀).nonneg
  have ℓ0 := (gW b₀).nonneg
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans (hs s h)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = placeRate m n r N V τ ℓ T lam := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε, placeRate]; positivity
  have mE := fun i => (hL.energy i).measurable
  -- one place and one transition
  have gap : ∀ σ ∈ Icc s₀ s₁, ∀ b i k, ‖placeGap (L.profile i k) (u b) T (Θ b) (mult (fun κ => ph (-(σ * L.energy k κ))) (turned (W b σ) (Pi.single (j b) (x b)) k))‖ ≤ ε :=
    fun σ hσ b i k => by
    have tW := (hW b).tame hσ k (j b)
    have tg : Tame (L.profile i k) := ⟨(hL.profile i k).measurable, B, hL.profile_le i k⟩
    rw [placeGap_phase tg (cu b) T (θ' := fun κ => σ * L.energy k κ) (cΘ b) ((mE k).const_mul σ), turned_single]
    have b1 := (gW b).le_one σ hσ
    have nx : ‖mult (fun κ => W b σ κ k (j b)) (x b)‖ ≤ N := ((norm_mult_le tW.meas (fun κ => b1 κ _ _) _).trans_eq (one_mul _)).trans (hN b)
    have key := norm_placeGap_le_rate (v := v k) tg (hR.waves i k) (θ := fun κ => Θ b κ + σ * L.energy k κ) ((cΘ b).add ((mE k).const_mul σ)) (cu b) hT (r := 2 * r) (b := τ)
      (by positivity) τ0 (fun η κ => ?_) (((hx b).mult hT ℓ0 tW.meas (fun κ => b1 κ _ _) fun κ κ' => (gW b).slope σ hσ κ κ' _ _)) ((hV b k).mult tW.meas fun κ => b1 κ _ _)
    · refine key.trans ?_
      rw [hε, placeRate]
      have q1 : ℓ * ‖x b‖ / T ≤ ℓ * N / T := by have := hN b; gcongr
      have q2 : 2 * r * ‖mult (fun κ => W b σ κ k (j b)) (x b)‖ / T ≤ 2 * r * N / T := by gcongr
      have q3 : lam + ℓ * ‖x b‖ / T + τ * V / T ≤ lam + (ℓ * N + τ * V) / T := by rw [add_div]; linarith
      exact add_le_add (mul_le_mul_of_nonneg_left q3 m0) (mul_le_mul_of_nonneg_left q2 n0)
    · have h1 := hΘ b η κ
      have h2 := hR.slopes.slope k (T⁻¹ • η) κ
      rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
      have h3 : |⟪η, v k κ⟫_ℝ| ≤ ‖η‖ * ‖v k κ‖ := abs_real_inner_le_norm _ _
      have hσ' := hs σ hσ
      have e : Θ b κ + σ * L.energy k κ - (Θ b (κ - T⁻¹ • η) + σ * L.energy k (κ - T⁻¹ • η)) - ⟪η, u b κ⟫_ℝ = (Θ b κ - Θ b (κ - T⁻¹ • η) - ⟪η, u b κ⟫_ℝ) +
          (σ * (L.energy k κ - L.energy k (κ - T⁻¹ • η) - T⁻¹ * ⟪η, v k κ⟫_ℝ) + σ * (T⁻¹ * ⟪η, v k κ⟫_ℝ)) := by ring
      rw [e]
      have h4 : |σ * (L.energy k κ - L.energy k (κ - T⁻¹ • η) - T⁻¹ * ⟪η, v k κ⟫_ℝ)| ≤ T * (r * (T⁻¹ * ‖η‖) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul (hσ'.trans hτ) h2 (abs_nonneg _) hT.le
      have h5 : |σ * (T⁻¹ * ⟪η, v k κ⟫_ℝ)| ≤ τ * (T⁻¹ * (‖η‖ * ‖v k κ‖)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ T⁻¹)]; gcongr
      refine ((abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h4 h5)))).trans_eq ?_
      field_simp
      ring
  -- the residual
  have res : ∀ σ ∈ Icc s₀ s₁, sizeOf₂ (L.placeError u T Θ σ fun b => turned (W b σ) (Pi.single (j b) (x b))) ≤ Real.sqrt (Fintype.card ι) * (Fintype.card β * (a * ε)) := fun σ hσ => by
    refine sizeOf₂_le_of_forall (by positivity) fun i => ?_
    rw [Lasers.placeError, norm_smul, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * ε) fun b _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (hR.row i σ) ε0)))
    rw [norm_smul, norm_mult_ph (θ := fun κ => σ * L.energy i κ) ((mE i).const_mul σ)]
    exact mul_le_mul_of_nonneg_left (gap σ hσ b i k) (norm_nonneg _)
  have sub : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right h.2
  have cc : ContinuousOn (fun s => branchSum Θ fun b => turned (W b s) (Pi.single (j b) (x b))) (Icc s₀ s₁) := by
    refine continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun b _ => ?_
    exact (mult (fun κ => ph (-Θ b κ))).continuous.comp_continuousOn (continuousOn_pi.1 ((hW b).continuousOn_turned _) i)
  have key := _root_.PhyslibColdAtoms.Scattering.sizeOf₂_le (T := T) hL hH h.1 (d := fun s => y s - branchSum Θ fun b => turned (W b s) (Pi.single (j b) (x b)))
    (e := fun s => -L.placeError u T Θ s fun b => turned (W b s) (Pi.single (j b) (x b))) ((hy.cont.sub cc).mono sub) (fun σ hσ => ?_)
    (H := fun σ => (σ - s₀) * (Real.sqrt (Fintype.card ι) * (Fintype.card β * (a * ε)))) (H' := fun _ => Real.sqrt (Fintype.card ι) * (Fintype.card β * (a * ε)))
    (by fun_prop) (fun σ _ => by simpa using ((hasDerivWithinAt_id σ (Ici σ)).sub_const s₀).mul_const (Real.sqrt (Fintype.card ι) * (Fintype.card β * (a * ε)))) (fun σ hσ => ?_)
  · simpa [hε] using key
  · have hσ' : σ ∈ Ico s₀ s₁ := ⟨hσ.1, hσ.2.trans_le h.2⟩
    refine ((hy.deriv σ hσ').sub (hasDerivWithinAt_branchSum hL hA T cΘ cu hW _ hσ')).congr_deriv ?_
    rw [← Lasers.push_sub]; abel
  · have e : sizeOf₂ (-L.placeError u T Θ σ fun b => turned (W b σ) (Pi.single (j b) (x b))) = sizeOf₂ (L.placeError u T Θ σ fun b => turned (W b σ) (Pi.single (j b) (x b))) := by
      simp only [sizeOf₂, Pi.neg_apply, norm_neg]
    rw [e]
    exact res σ (sub ⟨hσ.1, hσ.2.le⟩)

omit [Fintype β] [DecidableEq ι] [Fintype ι] in
lemma placeRate_mono {m n r N V τ ℓ ℓ' ℓ'' t lam lam' : ℝ} {T : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (r0 : 0 ≤ r) (N0 : 0 ≤ N) (V0 : 0 ≤ V) (τ0 : 0 ≤ τ) (h0' : 0 ≤ ℓ') (ht : 0 < t)
    (hT : t ≤ T) (hl : lam' ≤ lam + ℓ * N / t) (hℓ : ℓ + ℓ' ≤ ℓ'') : placeRate m n r N V τ ℓ' T lam' ≤ placeRate m n r N V τ ℓ'' t lam := by
  have hT0 : 0 < T := ht.trans_le hT
  have k1 : (ℓ' * N + τ * V) / T ≤ (ℓ' * N + τ * V) / t := by gcongr
  have k2 : 2 * r * N / T ≤ 2 * r * N / t := by gcongr
  have k3 : (ℓ * N + ℓ' * N) / t ≤ ℓ'' * N / t := by rw [← add_mul]; gcongr
  have k4 : lam' + (ℓ' * N + τ * V) / T ≤ lam + (ℓ'' * N + τ * V) / t := by
    rw [add_div] at k1 k3 ⊢
    rw [add_div] at k1
    rw [add_div]
    linarith
  exact add_le_add (mul_le_mul_of_nonneg_left k4 m0) (mul_le_mul_of_nonneg_left k2 n0)

/-- **Two pulses with a flight of the time `t` before each of them**: how far the atom is from the sum over its paths. `d` is how far it is from its final momenta when the first pulse
begins. All the rest falls with the time of flight as `placeRate` does. -/
theorem two_pulses_le {L' : Lasers ι S} (hA : 0 ≤ A) (hL : L.Regular A B) (hL' : L'.Regular A B) (hH : L.Hermitian) (hH' : L'.Hermitian) (hR : L.Rated v a m n r)
    (hR' : L'.Rated v a m n r) {t τ : ℝ} (ht : 0 < t) (hτ : τ ≤ t) {s₀ s₁ r₀ r₁ : ℝ} (hs : s₀ ≤ s₁) (hs' : ∀ s ∈ Icc s₀ s₁, |s| ≤ τ) (hr' : ∀ s ∈ Icc r₀ r₁, |s| ≤ τ)
    {W : ι → ℝ → S → Matrix ι ι ℂ} (hW : ∀ j, L.Turns (v j) s₀ s₁ (W j)) (W0 : ∀ j κ, W j s₀ κ = 1) {W' : ι × ι → ℝ → S → Matrix ι ι ℂ}
    (hW' : ∀ c, L'.Turns (fun κ => (1 / 2 : ℝ) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c)) (W0' : ∀ c κ, W' c r₀ κ = 1) {ℓ ℓ' : ℝ} (gW : ∀ j, Sloped (W j) s₀ s₁ ℓ)
    (gW' : ∀ c, Sloped (W' c) r₀ r₁ ℓ') {f : ι → Packet S} {N lam V : ℝ} (hN : ∀ i, ‖f i‖ ≤ N) (hx : ∀ i, Steady t lam (f i)) (hV : ∀ i k, Spread (v k) V (f i))
    {y z : ℝ → ι → Packet S} (hy : L.Moves t s₀ s₁ y) {d : ℝ} (start : sizeOf₂ (y s₀ - fun i => mult (fun κ => ph (-(t * L.energy i κ))) (f i)) ≤ d)
    (hz : L'.Moves (2 * t) r₀ r₁ z) (flight : ∀ i, z r₀ i = mult (fun κ => ph (-(t * L.energy i κ))) (y s₁ i)) {ρ : ℝ} (hρ : ρ ∈ Icc r₀ r₁) :
    sizeOf₂ (z ρ - fun i => ∑ c : ι × ι, mult (fun κ => ph (-(t * (L.energy c.1 κ + L.energy c.2 κ)))) (pathPart (fun j => W j s₁) (fun c => W' c ρ) f i c)) ≤
      d + Real.sqrt (Fintype.card ι) * (Fintype.card ι * (s₁ - s₀) + Fintype.card ι ^ 2 * (r₁ - r₀)) * (a * placeRate m n r N V τ (ℓ + ℓ') t lam) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa [sizeOf₂] using (sizeOf₂_nonneg _).trans start
  have mE := fun i => (hL.energy i).measurable
  have tp : ∀ i, Tame fun κ => ph (-(t * L.energy i κ)) := fun i => tame_ph (θ := fun κ => -(t * L.energy i κ)) ((mE i).const_mul _).neg
  have T0 : ∀ j F, turned (W j s₀) F = F := fun j F => by rw [show W j s₀ = fun _ => 1 from funext (W0 j)]; exact turned_one F
  have T0' : ∀ c F, turned (W' c r₀) F = F := fun c F => by rw [show W' c r₀ = fun _ => 1 from funext (W0' c)]; exact turned_one F
  have m0 : 0 ≤ m ∧ 0 ≤ n := by
    obtain ⟨μ, G, -, -, -, -, h1, h2, -⟩ := hR.waves i₀ i₀
    exact ⟨(integral_nonneg fun η => by positivity).trans h1, (integral_nonneg fun η => by positivity).trans h2⟩
  obtain ⟨m0, n0⟩ := m0
  have a0 : 0 ≤ a := (Finset.sum_nonneg fun k _ => norm_nonneg _).trans (hR.row i₀ 0)
  have r0 := hR.r_nonneg
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN i₀)
  have V0 := (hV i₀ i₀).nonneg
  have ℓ0 := (gW i₀).nonneg
  have ℓ0' := (gW' (i₀, i₀)).nonneg
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans (hr' ρ hρ)
  have ms : s₁ ∈ Icc s₀ s₁ := right_mem_Icc.2 hs
  obtain ⟨P, hP⟩ : ∃ P, P = placeRate m n r N V τ (ℓ + ℓ') t lam := ⟨_, rfl⟩
  have mono1 : placeRate m n r N V τ ℓ t lam ≤ P := by
    rw [hP]; exact placeRate_mono (ℓ := 0) m0 n0 r0 N0 V0 τ0 ℓ0 ht le_rfl (by simp) (by linarith)
  have mono2 : placeRate m n r N V τ ℓ' (2 * t) (lam + ℓ * N / (2 * t)) ≤ P := by
    rw [hP]; exact placeRate_mono (ℓ := ℓ) m0 n0 r0 N0 V0 τ0 ℓ0' ht (by linarith) (by gcongr; linarith) le_rfl
  -- the first pulse
  have k1 := Lasers.Moves.branches_le hL hA hH hR ht hτ (Θ := fun j κ => t * L.energy j κ) (fun j => (mE j).const_mul _) hR.slopes.meas (fun j η κ => by
    have h := hR.slopes.slope j (t⁻¹ • η) κ
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity)] at h
    have e : t * L.energy j κ - t * L.energy j (κ - t⁻¹ • η) - ⟪η, v j κ⟫_ℝ = t * (L.energy j κ - L.energy j (κ - t⁻¹ • η) - t⁻¹ * ⟪η, v j κ⟫_ℝ) := by field_simp
    rw [e, abs_mul, abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left h ht.le).trans_eq ?_
    field_simp) hs' hW gW (j := id) hN hx hV hy ms
  have e0 : (branchSum (fun j κ => t * L.energy j κ) fun j => turned (W j s₀) (Pi.single (id j) (f j))) = fun i => mult (fun κ => ph (-(t * L.energy i κ))) (f i) := by
    funext i
    simp only [branchSum, T0, id]
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  rw [e0] at k1
  -- the flight
  have k2 : sizeOf₂ (z r₀ - branchSum (fun c : ι × ι => fun κ => t * (L.energy c.1 κ + L.energy c.2 κ)) fun c => turned (W' c r₀)
      (Pi.single c.2 (mult (fun κ => W c.1 s₁ κ c.2 c.1) (f c.1)))) =
      sizeOf₂ (y s₁ - branchSum (fun j κ => t * L.energy j κ) fun j => turned (W j s₁) (Pi.single (id j) (f j))) := by
    simp only [sizeOf₂]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Pi.sub_apply, Pi.sub_apply, ← norm_mult_ph (θ := fun κ => -(t * L.energy i κ)) ((mE i).const_mul _).neg (y s₁ i - _), map_sub, ← flight]
    congr 2
    simp only [branchSum, T0', id]
    simp only [turned_single, map_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, mult_mult (tp i) (tp j)]
    congr 2
    funext κ
    rw [← ph_add]; congr 1; ring
  -- the second pulse
  have b1 := fun j => (gW j).le_one s₁ ms
  have t1 := fun j i k => (hW j).tame ms i k
  have st2 : ∀ i, Steady (2 * t) lam (f i) := fun i η => by
    have h := hx i ((1 / 2 : ℝ) • η)
    have e : t⁻¹ • (1 / 2 : ℝ) • η = (2 * t)⁻¹ • η := by rw [smul_smul]; congr 1; field_simp
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg η]) (hx i).nonneg)
  have k3 := Lasers.Moves.branches_le hL' hA hH' hR' (T := 2 * t) (by positivity) (hτ.trans (by linarith)) (Θ := fun (c : ι × ι) κ => t * (L.energy c.1 κ + L.energy c.2 κ))
    (fun c => ((mE c.1).add (mE c.2)).const_mul _) (u := fun c κ => (1 / 2 : ℝ) • (v c.1 κ + v c.2 κ))
    (fun c => ((hR.slopes.meas c.1).add (hR.slopes.meas c.2)).const_smul _) (fun c η κ => by
      have h1 := hR.slopes.slope c.1 ((2 * t)⁻¹ • η) κ
      have h2 := hR.slopes.slope c.2 ((2 * t)⁻¹ • η) κ
      rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity)] at h1 h2
      have e : t * (L.energy c.1 κ + L.energy c.2 κ) - t * (L.energy c.1 (κ - (2 * t)⁻¹ • η) + L.energy c.2 (κ - (2 * t)⁻¹ • η)) - ⟪η, (1 / 2 : ℝ) • (v c.1 κ + v c.2 κ)⟫_ℝ =
          t * ((L.energy c.1 κ - L.energy c.1 (κ - (2 * t)⁻¹ • η) - (2 * t)⁻¹ * ⟪η, v c.1 κ⟫_ℝ) + (L.energy c.2 κ - L.energy c.2 (κ - (2 * t)⁻¹ • η) - (2 * t)⁻¹ * ⟪η, v c.2 κ⟫_ℝ)) := by
        rw [inner_smul_right, inner_add_right]; field_simp; ring
      rw [e, abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) ht.le).trans_eq ?_
      field_simp; ring) hr' hW' gW' (j := fun c => c.2) (x := fun c => mult (fun κ => W c.1 s₁ κ c.2 c.1) (f c.1))
    (fun c => ((norm_mult_le (t1 c.1 _ _).meas (fun κ => b1 _ κ _ _) _).trans_eq (one_mul _)).trans (hN c.1)) (lam := lam + ℓ * N / (2 * t))
    (fun c => ((st2 c.1).mult (by positivity) ℓ0 (t1 c.1 _ _).meas (fun κ => b1 _ κ _ _) fun κ κ' => (gW c.1).slope s₁ ms κ κ' _ _).mono (by have := hN c.1; gcongr))
    (fun c k => (hV c.1 k).mult (t1 c.1 _ _).meas fun κ => b1 _ κ _ _) hz hρ
  have e3 : (branchSum (fun (c : ι × ι) κ => t * (L.energy c.1 κ + L.energy c.2 κ)) fun c => turned (W' c ρ) (Pi.single c.2 (mult (fun κ => W c.1 s₁ κ c.2 c.1) (f c.1)))) =
      fun i => ∑ c : ι × ι, mult (fun κ => ph (-(t * (L.energy c.1 κ + L.energy c.2 κ)))) (pathPart (fun j => W j s₁) (fun c => W' c ρ) f i c) := by
    funext i
    simp only [branchSum, turned_single, pathPart]
  rw [e3, k2] at k3
  rw [← hP]
  refine k3.trans ?_
  have q := Real.sqrt_nonneg (Fintype.card ι)
  have l1 : (s₁ - s₀) * (Real.sqrt (Fintype.card ι) * (Fintype.card ι * (a * placeRate m n r N V τ ℓ t lam))) ≤ (s₁ - s₀) * (Real.sqrt (Fintype.card ι) * (Fintype.card ι * (a * P))) := by
    have : 0 ≤ s₁ - s₀ := sub_nonneg.2 hs
    gcongr
  have P0 : 0 ≤ P := by rw [hP, placeRate]; have := (hx i₀).nonneg; positivity
  have l2 : (ρ - r₀) * (Real.sqrt (Fintype.card ι) * (Fintype.card (ι × ι) * (a * placeRate m n r N V τ ℓ' (2 * t) (lam + ℓ * N / (2 * t))))) ≤
      (r₁ - r₀) * (Real.sqrt (Fintype.card ι) * (Fintype.card ι ^ 2 * (a * P))) := by
    have h1 : 0 ≤ ρ - r₀ := sub_nonneg.2 hρ.1
    have h2 : ρ - r₀ ≤ r₁ - r₀ := by linarith [hρ.2]
    rw [Fintype.card_prod, Nat.cast_mul, ← sq]
    refine mul_le_mul h2 (by gcongr) ?_ (h1.trans h2)
    have : 0 ≤ placeRate m n r N V τ ℓ' (2 * t) (lam + ℓ * N / (2 * t)) := by rw [placeRate]; have := (hx i₀).nonneg; positivity
    positivity
  nlinarith [k1, l1, l2, start]

end Rate

end PhyslibColdAtoms.Scattering
