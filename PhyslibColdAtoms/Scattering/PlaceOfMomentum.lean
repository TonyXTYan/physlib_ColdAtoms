/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PacketScattering
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# After a long flight the place of an atom follows from its momentum

## Overview

Between two events an atom flies freely, and each momentum `κ` only gets a phase `e^{-iΘ(κ)}` that grows with the time. This file proves that the place then follows from the
momentum: a function `g(x/T)` of the place acts on the atom like the function `g(u(κ))` of its momentum, where `u` is the change of the phase with the momentum per time `T`. For
one free flight `u` is the velocity. For two flights with a kick between them it is their mean velocity.

## Key results

* `mult`, `shift` : multiplication by a function of the momentum, and a shift of all momenta.
* `inSpace_shift` : a plane wave `e^{i⟨a, x⟩}` in space is a shift by `a` in momentum.
* `atPlace` : the function `g(x/T)` of the place, for a wave given by its momenta.
* `tendsto_place_inner` : the distribution of `x/T` tends to the one of `u(κ)`, by Lévy's continuity theorem.
* `tendsto_atPlace` : **`g(x/T)` acts like `g(u(κ))`** on every square-integrable wave, for continuous bounded `g`, in the mean square.

## Hypotheses

The phases `Θ_n` are measurable, and `Θ_n(κ) - Θ_n(κ - η/T_n)` tends to `⟨η, u(κ)⟩` for all `κ` and `η`. This is a limit for long flights, with no rate.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter FourierTransform
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-! ## A. Multiplication and shifts -/

section Tame

variable {X : Type*} [MeasurableSpace X] {m m' : X → ℂ}

/-- A measurable and bounded function, by which a packet can be multiplied. -/
structure Tame (m : X → ℂ) : Prop where
  meas : Measurable m
  bdd : ∃ C, ∀ x, ‖m x‖ ≤ C

lemma Tame.mul (h : Tame m) (h' : Tame m') : Tame fun x => m x * m' x := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  exact ⟨h.meas.mul h'.meas, C * C', fun x => by
    rw [norm_mul]; exact mul_le_mul (hC x) (hC' x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))⟩

lemma Tame.sub (h : Tame m) (h' : Tame m') : Tame fun x => m x - m' x := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  exact ⟨h.meas.sub h'.meas, C + C', fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hC' x))⟩

lemma Tame.conj (h : Tame m) : Tame fun x => conj (m x) :=
  ⟨Complex.continuous_conj.measurable.comp h.meas, by simpa using h.bdd⟩

lemma tame_ph {θ : X → ℝ} (h : Measurable θ) : Tame fun x => ph (θ x) :=
  ⟨by unfold ph; fun_prop, 1, fun x => (norm_ph _).le⟩

lemma tame_ph_neg {θ : X → ℝ} (h : Measurable θ) : Tame fun x => ph (-θ x) := tame_ph (θ := fun x => -θ x) h.neg

lemma Tame.comp {Y : Type*} [MeasurableSpace Y] (h : Tame m) {u : Y → X} (hu : Measurable u) : Tame fun y => m (u y) :=
  ⟨h.meas.comp hu, h.bdd.imp fun _ h _ => h _⟩

lemma tame_const (c : ℂ) : Tame fun _ : X => c := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

end Tame

open Classical in
/-- Multiplication by the function `m`. -/
noncomputable def mult (m : S → ℂ) : Packet S →L[ℂ] Packet S :=
  if h : Tame m then mulBy m h.meas h.bdd.choose h.bdd.choose_spec else 0

section Mult

variable {m m' : S → ℂ}

lemma coeFn_mult (h : Tame m) (f : Packet S) : mult m f =ᵐ[volume] fun x => m x * f x := by
  rw [mult, dite_eq_left h]; exact coeFn_mulBy _ _ f

lemma norm_mult_le (h : Measurable m) {C : ℝ} (hC : ∀ x, ‖m x‖ ≤ C) (f : Packet S) : ‖mult m f‖ ≤ C * ‖f‖ := by
  refine norm_packet_le_of_ae ?_
  filter_upwards [coeFn_mult ⟨h, C, hC⟩ f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

lemma mult_mult (h : Tame m) (h' : Tame m') (f : Packet S) : mult m (mult m' f) = mult (fun x => m x * m' x) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mult h (mult m' f), coeFn_mult h' f, coeFn_mult (h.mul h') f] with x h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

lemma mult_sub_mult (h : Tame m) (h' : Tame m') (f : Packet S) : mult m f - mult m' f = mult (fun x => m x - m' x) f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (mult m f) (mult m' f), coeFn_mult h f, coeFn_mult h' f, coeFn_mult (h.sub h') f] with x h0 h1 h2 h3
  rw [h0, Pi.sub_apply, h1, h2, h3, sub_mul]

lemma mult_one (f : Packet S) : mult (fun _ : S => (1 : ℂ)) f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mult (tame_const (1 : ℂ)) f] with x h1
  rw [h1, one_mul]

lemma norm_mult_ph {θ : S → ℝ} (h : Measurable θ) (f : Packet S) : ‖mult (fun x => ph (θ x)) f‖ = ‖f‖ := by
  refine le_antisymm ((norm_mult_le (tame_ph h).meas (fun x => (norm_ph _).le) f).trans_eq (one_mul _)) ?_
  have e : f = mult (fun x => ph (-θ x)) (mult (fun x => ph (θ x)) f) := by
    rw [mult_mult (tame_ph_neg h) (tame_ph h)]
    simp only [← ph_add, neg_add_cancel, ph_zero, mult_one]
  conv_lhs => rw [e]
  exact (norm_mult_le (tame_ph_neg h).meas (fun x => (norm_ph _).le) _).trans_eq (one_mul _)

/-- A product of three phases and functions, in the order in which it comes up. -/
lemma mult_ph_cancel {θ : S → ℝ} (h : Measurable θ) (f : Packet S) : mult (fun x => ph (θ x)) (mult (fun x => ph (-θ x)) f) = f := by
  rw [mult_mult (tame_ph h) (tame_ph_neg h)]
  simp only [← ph_add, add_neg_cancel, ph_zero, mult_one]

lemma inner_mult (h : Tame m) (f g : Packet S) : ⟪f, mult m g⟫_ℂ = ∫ x, m x * (conj (f x) * g x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mult h g] with x hx
  rw [hx, RCLike.inner_apply]; ring

/-- The adjoint of a multiplication. -/
lemma inner_mult_left (h : Tame m) (f g : Packet S) : ⟪mult m f, g⟫_ℂ = ⟪f, mult (fun x => conj (m x)) g⟫_ℂ := by
  rw [inner_mult h.conj, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mult h f] with x hx
  rw [hx, RCLike.inner_apply, map_mul]; ring

lemma integrable_norm_sq_packet (f : Packet S) : Integrable (fun x => ‖f x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

lemma norm_mult_sq (h : Tame m) (f : Packet S) : ‖mult m f‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 * ‖f x‖ ^ 2 := by
  rw [norm_sq_packet]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mult h f] with x hx
  rw [hx, norm_mul, mul_pow]

/-- If bounded functions fall to zero at each point, so does what they do to a packet. -/
lemma tendsto_mult_zero {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {m : α → S → ℂ} (h : ∀ᶠ a in l, Measurable (m a)) {C : ℝ}
    (hC : ∀ᶠ a in l, ∀ x, ‖m a x‖ ≤ C) (hl : ∀ x, Tendsto (fun a => m a x) l (𝓝 0)) (f : Packet S) :
    Tendsto (fun a => ‖mult (m a) f‖) l (𝓝 0) := by
  have i := (integrable_norm_sq_packet f).const_mul (C ^ 2)
  have key : Tendsto (fun a => ∫ x, ‖m a x‖ ^ 2 * ‖f x‖ ^ 2) l (𝓝 (∫ _ : S, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (h.mono fun a h => ?_) (hC.mono fun a hC => ae_of_all _ fun x => ?_) i
      (ae_of_all _ fun x => ?_)
    · exact (h.norm.pow_const 2).aestronglyMeasurable.mul (integrable_norm_sq_packet f).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) (sq_nonneg _)
    · simpa using ((hl x).norm.pow 2).mul_const (‖f x‖ ^ 2)
  have e : ∀ᶠ a in l, Real.sqrt (∫ x, ‖m a x‖ ^ 2 * ‖f x‖ ^ 2) = ‖mult (m a) f‖ := by
    filter_upwards [h, hC] with a h hC
    rw [← norm_mult_sq ⟨h, C, hC⟩, Real.sqrt_sq (norm_nonneg _)]
  refine Tendsto.congr' e ?_
  simpa using key.sqrt

/-- **Multiplications converge** if the functions do at each point and stay bounded. -/
theorem tendsto_mult {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {m : α → S → ℂ} {m₀ : S → ℂ} (h : ∀ᶠ a in l, Measurable (m a)) {C : ℝ}
    (hC : ∀ᶠ a in l, ∀ x, ‖m a x‖ ≤ C) (h₀ : Tame m₀) (hl : ∀ x, Tendsto (fun a => m a x) l (𝓝 (m₀ x))) (f : Packet S) :
    Tendsto (fun a => mult (m a) f) l (𝓝 (mult m₀ f)) := by
  obtain ⟨C₀, hC₀⟩ := h₀.bdd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have k := tendsto_mult_zero (l := l) (m := fun a x => m a x - m₀ x) (h.mono fun a h => h.sub h₀.meas) (C := C + C₀)
    (hC.mono fun a hC x => (norm_sub_le _ _).trans (add_le_add (hC x) (hC₀ x))) (fun x => by simpa using (hl x).sub_const (m₀ x)) f
  refine k.congr' ?_
  filter_upwards [h, hC] with a h hC
  rw [mult_sub_mult ⟨h, C, hC⟩ h₀]

end Mult

lemma measurePreserving_shift (a : S) : MeasurePreserving (fun x : S => x - a) volume volume := measurePreserving_sub_right _ a

/-- The packet moved by `a`. -/
noncomputable def shift (a : S) (f : Packet S) : Packet S := Lp.compMeasurePreserving (fun x : S => x - a) (measurePreserving_shift a) f

lemma coeFn_shift (a : S) (f : Packet S) : shift a f =ᵐ[volume] fun x => f (x - a) := Lp.coeFn_compMeasurePreserving _ _

lemma norm_shift (a : S) (f : Packet S) : ‖shift a f‖ = ‖f‖ := Lp.norm_compMeasurePreserving _ _

lemma shift_mult {m : S → ℂ} (h : Tame m) (a : S) (f : Packet S) : shift a (mult m f) = mult (fun x => m (x - a)) (shift a f) := by
  have h' : Tame fun x => m (x - a) := ⟨h.meas.comp (by fun_prop), h.bdd.imp fun C hC x => hC _⟩
  refine Lp.ext ?_
  filter_upwards [coeFn_shift a (mult m f), coeFn_mult h' (shift a f), coeFn_shift a f, (measurePreserving_shift a).quasiMeasurePreserving.ae (coeFn_mult h f)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- A packet hardly changes when it is moved by a little. -/
lemma tendsto_shift {α : Type*} {l : Filter α} {a : α → S} (h : Tendsto a l (𝓝 0)) (f : Packet S) : Tendsto (fun i => shift (a i) f) l (𝓝 f) := by
  have c : Continuous fun a : S => (⟨fun x => x - a, by fun_prop⟩ : C(S, S)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by change Continuous fun y : S × S => y.2 - y.1; fun_prop)
  have k := Filter.Tendsto.compMeasurePreservingLp (p := 2) (tendsto_const_nhds (x := f) (f := l)) ((c.tendsto 0).comp h)
    (fun i => measurePreserving_shift (a i)) (measurePreserving_shift 0) (by norm_num)
  have e : Lp.compMeasurePreserving (fun x : S => x - 0) (measurePreserving_shift 0) f = f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_shift (0 : S))] with x hx
    rw [hx]; simp
  have k' : Tendsto (fun i => shift (a i) f) l (𝓝 (Lp.compMeasurePreserving (fun x : S => x - 0) (measurePreserving_shift 0) f)) := k
  rwa [e] at k'

/-! ## B. From momenta to places -/

/-- **The wave in space** of a packet of wave vectors, as a function of `y = x/2π`. -/
noncomputable def inSpace : Packet S ≃ₗᵢ[ℂ] Packet S := (Lp.fourierTransformₗᵢ S ℂ).symm

lemma coeFn_shift_of_ae (a : S) {f : Packet S} {g : S → ℂ} (h : f =ᵐ[volume] g) : shift a f =ᵐ[volume] fun x => g (x - a) :=
  (coeFn_shift a f).trans ((measurePreserving_shift a).quasiMeasurePreserving.ae_eq_comp h)

lemma shift_toLp (a : S) (g : SchwartzMap S ℂ) : shift a (g.toLp 2) = (g.compSubConstCLM ℂ a).toLp 2 := by
  have r := (g.compSubConstCLM ℂ a).coeFn_toLp 2 volume
  refine Lp.ext ?_
  filter_upwards [coeFn_shift_of_ae a (g.coeFn_toLp 2 volume), r] with x h1 h2
  exact h1.trans h2.symm

lemma inSpace_toLp (g : SchwartzMap S ℂ) : inSpace (g.toLp 2) = (𝓕⁻ g).toLp 2 := SchwartzMap.toLp_fourierInv_eq g

lemma fourierInv_shift (a : S) (g : SchwartzMap S ℂ) (y : S) : 𝓕⁻ (g.compSubConstCLM ℂ a) y = ph (2 * Real.pi * ⟪a, y⟫_ℝ) * 𝓕⁻ g y := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq,
      ← integral_sub_right_eq_self (fun v => Real.fourierChar ⟪v, y⟫_ℝ • (g.compSubConstCLM ℂ a) v) (-a), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_sub_cancel_right, inner_add_left, AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul,
    Real.fourierChar_apply, ph, smul_eq_mul]
  ring

/-- **A packet that is moved in momentum** gets a plane wave in space. -/
theorem inSpace_shift (a : S) (f : Packet S) : inSpace (shift a f) = mult (fun y => ph (2 * Real.pi * ⟪a, y⟫_ℝ)) (inSpace f) := by
  have ms : Continuous fun f : Packet S => shift a f := (Lp.isometry_compMeasurePreserving (measurePreserving_shift a)).continuous
  have t : Tame fun y : S => ph (2 * Real.pi * ⟪a, y⟫_ℝ) := tame_ph (by fun_prop)
  have cl : IsClosed {f : Packet S | inSpace (shift a f) = mult (fun y => ph (2 * Real.pi * ⟪a, y⟫_ℝ)) (inSpace f)} :=
    isClosed_eq (inSpace.continuous.comp ms) ((ContinuousLinearMap.continuous _).comp inSpace.continuous)
  have d := (SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := S) (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
  refine d.induction_on (p := fun f => f ∈ {f : Packet S | inSpace (shift a f) = mult (fun y => ph (2 * Real.pi * ⟪a, y⟫_ℝ)) (inSpace f)}) f cl fun g => ?_
  change inSpace (shift a (g.toLp 2)) = mult _ (inSpace (g.toLp 2))
  rw [shift_toLp, inSpace_toLp, inSpace_toLp]
  refine Lp.ext ?_
  filter_upwards [(𝓕⁻ (g.compSubConstCLM ℂ a)).coeFn_toLp 2 volume, coeFn_mult t ((𝓕⁻ g).toLp 2), (𝓕⁻ g).coeFn_toLp 2 volume] with y h1 h2 h3
  rw [h1, h2, h3, fourierInv_shift]

/-- **What depends on the place** `x`, over the time `T` since the collision: multiplication of the wave in space by `g(x/T)`. -/
noncomputable def atPlace (g : S → ℂ) (T : ℝ) : Packet S →L[ℂ] Packet S :=
  ((inSpace (S := S)).symm.toContinuousLinearEquiv : Packet S →L[ℂ] Packet S) ∘L mult (fun y => g ((2 * Real.pi / T) • y)) ∘L
    ((inSpace (S := S)).toContinuousLinearEquiv : Packet S →L[ℂ] Packet S)

section Place

variable {g : S → ℂ}

lemma atPlace_apply (g : S → ℂ) (T : ℝ) (f : Packet S) : atPlace g T f = inSpace.symm (mult (fun y => g ((2 * Real.pi / T) • y)) (inSpace f)) := rfl

omit [FiniteDimensional ℝ S] in
lemma Tame.scaled (h : Tame g) (a : ℝ) : Tame fun y => g (a • y) := ⟨h.meas.comp (by fun_prop), h.bdd.imp fun _ hC _ => hC _⟩

lemma norm_atPlace_le (h : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (T : ℝ) (f : Packet S) : ‖atPlace g T f‖ ≤ C * ‖f‖ := by
  rw [atPlace_apply, LinearIsometryEquiv.norm_map, ← inSpace.norm_map f]
  exact norm_mult_le (h.comp (by fun_prop)) (fun _ => hC _) _

lemma inner_atPlace (h : Tame g) (T : ℝ) (f f' : Packet S) :
    ⟪f, atPlace g T f'⟫_ℂ = ∫ y, g ((2 * Real.pi / T) • y) * (conj (inSpace f y) * inSpace f' y) := by
  rw [atPlace_apply, ← inSpace.inner_map_map, LinearIsometryEquiv.apply_symm_apply, inner_mult (h.scaled _)]

lemma norm_atPlace_sq (h : Tame g) (T : ℝ) (f : Packet S) : ((‖atPlace g T f‖ ^ 2 : ℝ) : ℂ) = ⟪f, atPlace (fun x => ((‖g x‖ ^ 2 : ℝ) : ℂ)) T f⟫_ℂ := by
  have h' : Tame fun x => ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨Complex.measurable_ofReal.comp (h.meas.norm.pow_const 2), C ^ 2, fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩
  rw [inner_atPlace h', atPlace_apply, LinearIsometryEquiv.norm_map, norm_mult_sq (h.scaled _), ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-! ## C. The place of a fast packet

The packet is `e^{-iΘ}f`. A plane wave in the place moves it by a small momentum, and the phase then changes by the slope of `Θ`. -/

variable {Θ : ℕ → S → ℝ} {T : ℕ → ℝ} {u : S → S}

/-- What the places look like through a plane wave. -/
lemma tendsto_planeWave (cΘ : ∀ n, Measurable (Θ n)) (cu : Measurable u) (hT : Tendsto T atTop atTop)
    (h : ∀ η κ, Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) atTop (𝓝 ⟪η, u κ⟫_ℝ)) (f : Packet S) (η : S) :
    Tendsto (fun n => ⟪mult (fun κ => ph (-Θ n κ)) f, atPlace (fun x => ph ⟪η, x⟫_ℝ) (T n) (mult (fun κ => ph (-Θ n κ)) f)⟫_ℂ) atTop
      (𝓝 ⟪f, mult (fun κ => ph ⟪η, u κ⟫_ℝ) f⟫_ℂ) := by
  have t : ∀ n, Tame fun κ => ph (-Θ n κ) := fun n => tame_ph_neg (cΘ n)
  have e : ∀ n, ⟪mult (fun κ => ph (-Θ n κ)) f, atPlace (fun x => ph ⟪η, x⟫_ℝ) (T n) (mult (fun κ => ph (-Θ n κ)) f)⟫_ℂ =
      ⟪f, mult (fun κ => ph (Θ n κ - Θ n (κ - (T n)⁻¹ • η))) (shift ((T n)⁻¹ • η) f)⟫_ℂ := fun n => by
    have e1 : (fun y : S => ph ⟪η, (2 * Real.pi / T n) • y⟫_ℝ) = fun y => ph (2 * Real.pi * ⟪(T n)⁻¹ • η, y⟫_ℝ) := by
      funext y; rw [inner_smul_right, real_inner_smul_left]; congr 1; ring
    have t2 : Tame fun κ => ph (-Θ n (κ - (T n)⁻¹ • η)) := tame_ph_neg ((cΘ n).comp (by fun_prop))
    rw [atPlace_apply, e1, ← inSpace_shift, LinearIsometryEquiv.symm_apply_apply, shift_mult (t n), inner_mult_left (t n), mult_mult (t n).conj t2]
    simp only [conj_ph, neg_neg, ← ph_add, ← sub_eq_add_neg]
  simp only [e]
  have m1 : ∀ n, Measurable fun κ => ph (Θ n κ - Θ n (κ - (T n)⁻¹ • η)) := fun n =>
    (tame_ph (θ := fun κ => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) ((cΘ n).sub ((cΘ n).comp (by fun_prop)))).meas
  have m0 : Tame fun κ => ph ⟪η, u κ⟫_ℝ := tame_ph (by fun_prop)
  have cp : Continuous ph := by unfold ph; fun_prop
  have k1 := tendsto_mult (l := atTop) (Eventually.of_forall m1) (C := 1) (Eventually.of_forall fun _ _ => (norm_ph _).le) m0 (fun κ => (cp.tendsto _).comp (h η κ)) f
  have k2 : Tendsto (fun n => shift ((T n)⁻¹ • η) f) atTop (𝓝 f) := tendsto_shift (by simpa using (tendsto_inv_atTop_zero.comp hT).smul_const η) f
  have k3 : Tendsto (fun n => mult (fun κ => ph (Θ n κ - Θ n (κ - (T n)⁻¹ • η))) (shift ((T n)⁻¹ • η) f)) atTop
      (𝓝 (mult (fun κ => ph ⟪η, u κ⟫_ℝ) f)) := by
    have k4 : Tendsto (fun n => mult (fun κ => ph (Θ n κ - Θ n (κ - (T n)⁻¹ • η))) (shift ((T n)⁻¹ • η) f - f)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (norm_mult_le (m1 n) (fun _ => (norm_ph _).le) _)) ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 k2).const_mul 1
    simpa using k4.add k1
  exact tendsto_const_nhds.inner k3

/-- **How the places are spread** after a long flight, for one packet: as the velocities `u` are. -/
lemma tendsto_place_self (cΘ : ∀ n, Measurable (Θ n)) (cu : Measurable u) (hT : Tendsto T atTop atTop)
    (h : ∀ η κ, Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) atTop (𝓝 ⟪η, u κ⟫_ℝ)) (cg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (f : Packet S) :
    Tendsto (fun n => ⟪mult (fun κ => ph (-Θ n κ)) f, atPlace g (T n) (mult (fun κ => ph (-Θ n κ)) f)⟫_ℂ) atTop
      (𝓝 ⟪f, mult (fun κ => g (u κ)) f⟫_ℂ) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hf' : 0 < ‖f‖ ^ 2 := by have := norm_pos_iff.2 hf; positivity
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Packet S, F = fun n => mult (fun κ => ph (-Θ n κ)) f := ⟨_, rfl⟩
  have nF : ∀ n, ‖inSpace (F n)‖ = ‖f‖ := fun n => by rw [LinearIsometryEquiv.norm_map, hF]; exact norm_mult_ph (θ := fun κ => -Θ n κ) (cΘ n).neg f
  -- the weights as probability measures
  obtain ⟨w, hw⟩ : ∃ w : Packet S → S → ENNReal, w = fun a x => ENNReal.ofReal (‖a x‖ ^ 2 / ‖f‖ ^ 2) := ⟨_, rfl⟩
  have mw : ∀ a, AEMeasurable (w a) volume := fun a => by
    rw [hw]; exact ((Lp.aestronglyMeasurable a).norm.aemeasurable.pow_const 2 |>.div_const _).ennreal_ofReal
  have pw : ∀ a : Packet S, ‖a‖ = ‖f‖ → IsProbabilityMeasure (volume.withDensity (w a)) := fun a ha => ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hw,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_norm_sq_packet a).div_const _) (ae_of_all _ fun x => by positivity), integral_div,
      ← norm_sq_packet, ha, div_self hf'.ne', ENNReal.ofReal_one]⟩
  have iw : ∀ (a : Packet S) (q : S → ℂ), ∫ x, q x ∂(volume.withDensity (w a)) = (∫ x, q x * (conj (a x) * a x)) / (‖f‖ ^ 2 : ℝ) := fun a q => by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (mw a) (ae_of_all _ fun x => by rw [hw]; exact ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hw]
    rw [ENNReal.toReal_ofReal (by positivity), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.real_smul]
    push_cast; ring
  obtain ⟨X, hX⟩ : ∃ X : ℕ → S → S, X = fun n y => (2 * Real.pi / T n) • y := ⟨_, rfl⟩
  have mX : ∀ n, Measurable (X n) := fun n => by rw [hX]; fun_prop
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ProbabilityMeasure S, ∀ n, (μ n : Measure S) = (volume.withDensity (w (inSpace (F n)))).map (X n) :=
    ⟨fun n => ⟨_, haveI := pw _ (nF n); (Measure.isProbabilityMeasure_map_iff (mX n).aemeasurable).2 inferInstance⟩, fun n => rfl⟩
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ProbabilityMeasure S, (μ₀ : Measure S) = (volume.withDensity (w f)).map u :=
    ⟨⟨_, haveI := pw f rfl; (Measure.isProbabilityMeasure_map_iff cu.aemeasurable).2 inferInstance⟩, rfl⟩
  have v : ∀ (q : S → ℂ), Continuous q → (∃ C, ∀ x, ‖q x‖ ≤ C) → (∀ n, ∫ x, q x ∂(μ n : Measure S) = ⟪F n, atPlace q (T n) (F n)⟫_ℂ / (‖f‖ ^ 2 : ℝ)) ∧
      ∫ x, q x ∂(μ₀ : Measure S) = ⟪f, mult (fun κ => q (u κ)) f⟫_ℂ / (‖f‖ ^ 2 : ℝ) := fun q cq hq => by
    have tq : Tame q := ⟨cq.measurable, hq⟩
    constructor
    · intro n
      rw [hμ, integral_map (mX n).aemeasurable cq.aestronglyMeasurable, iw, inner_atPlace tq, hX]
    · rw [hμ₀, integral_map cu.aemeasurable cq.aestronglyMeasurable, iw, inner_mult (tq.comp cu)]
  have cp : Continuous ph := by unfold ph; fun_prop
  have k : Tendsto μ atTop (𝓝 μ₀) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun η => ?_
    have e : ∀ ν : Measure S, charFun ν η = ∫ x, ph ⟪η, x⟫_ℝ ∂ν := fun ν => by
      rw [charFun_apply]; simp only [ph, real_inner_comm]
    obtain ⟨v1, v2⟩ := v (fun x => ph ⟪η, x⟫_ℝ) (cp.comp (by fun_prop)) ⟨1, fun x => (norm_ph _).le⟩
    simp only [e, v1, v2, hF]
    exact (tendsto_planeWave cΘ cu hT h f η).div_const _
  have k2 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 k (BoundedContinuousFunction.ofNormedAddCommGroup g cg C hC)
  obtain ⟨v1, v2⟩ := v g cg ⟨C, hC⟩
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, v1, v2] at k2
  have k3 := k2.mul_const ((‖f‖ ^ 2 : ℝ) : ℂ)
  have ne : ((‖f‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hf'.ne'
  simp only [div_mul_cancel₀ _ ne, hF] at k3
  exact k3

/-- The same for two packets. -/
lemma tendsto_place_inner (cΘ : ∀ n, Measurable (Θ n)) (cu : Measurable u) (hT : Tendsto T atTop atTop)
    (h : ∀ η κ, Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) atTop (𝓝 ⟪η, u κ⟫_ℝ)) (cg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (f f' : Packet S) :
    Tendsto (fun n => ⟪mult (fun κ => ph (-Θ n κ)) f, atPlace g (T n) (mult (fun κ => ph (-Θ n κ)) f')⟫_ℂ) atTop
      (𝓝 ⟪f, mult (fun κ => g (u κ)) f'⟫_ℂ) := by
  have k := fun q : Packet S => tendsto_place_self cΘ cu hT h cg hC q
  have pol : ∀ (A B : Packet S →L[ℂ] Packet S) (a b : Packet S), ⟪B a, A b⟫_ℂ =
      (⟪B (a + b), A (a + b)⟫_ℂ - ⟪B (a - b), A (a - b)⟫_ℂ - Complex.I * ⟪B (a + Complex.I • b), A (a + Complex.I • b)⟫_ℂ +
        Complex.I * ⟪B (a - Complex.I • b), A (a - Complex.I • b)⟫_ℂ) / 4 := fun A B a b => by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have e1 := fun n => pol (atPlace g (T n) ∘L mult (fun κ => ph (-Θ n κ))) (mult (fun κ => ph (-Θ n κ))) f f'
  have e2 := pol (mult (fun κ => g (u κ))) (ContinuousLinearMap.id ℂ _) f f'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
  simp only [e1]
  rw [e2]
  exact ((((k _).sub (k _)).sub ((k _).const_mul _)).add ((k _).const_mul _)).div_const _

/-- **After a long flight the place of an atom follows from its momentum.** The packet is `e^{-iΘ}f`, and `Θ` changes by `⟨η, u(κ)⟩` when the momentum
changes by `η/T`. Whatever depends on the place `x` through `g(x/T)` then acts as the number `g(u(κ))` on the momentum `κ`. -/
theorem tendsto_atPlace (cΘ : ∀ n, Measurable (Θ n)) (cu : Measurable u) (hT : Tendsto T atTop atTop)
    (h : ∀ η κ, Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) atTop (𝓝 ⟪η, u κ⟫_ℝ)) (cg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (f : Packet S) :
    Tendsto (fun n => ‖atPlace g (T n) (mult (fun κ => ph (-Θ n κ)) f) - mult (fun κ => ph (-Θ n κ)) (mult (fun κ => g (u κ)) f)‖) atTop (𝓝 0) := by
  have tg : Tame g := ⟨cg.measurable, C, hC⟩
  have tu : Tame fun κ => g (u κ) := ⟨cg.measurable.comp cu, C, fun _ => hC _⟩
  have cn : Continuous fun x => ((‖g x‖ ^ 2 : ℝ) : ℂ) := by fun_prop
  have hn : ∀ x, ‖((‖g x‖ ^ 2 : ℝ) : ℂ)‖ ≤ C ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have k1 := tendsto_place_self cΘ cu hT h cn hn f
  have k2 := tendsto_place_inner cΘ cu hT h cg hC (mult (fun κ => g (u κ)) f) f
  have e1 : ⟪f, mult (fun κ => ((‖g (u κ)‖ ^ 2 : ℝ) : ℂ)) f⟫_ℂ = ((‖mult (fun κ => g (u κ)) f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_mult (Tame.comp ⟨cn.measurable, C ^ 2, hn⟩ cu), norm_mult_sq tu, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; ring
  simp only [← norm_atPlace_sq tg, e1] at k1
  have e2 : ⟪mult (fun κ => g (u κ)) f, mult (fun κ => g (u κ)) f⟫_ℂ = ((‖mult (fun κ => g (u κ)) f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [e2] at k2
  have k3 := (Complex.continuous_re.tendsto _).comp k1
  have k4 := (Complex.continuous_re.tendsto _).comp k2
  simp only [Function.comp_def, Complex.ofReal_re] at k3 k4
  have k5 := (((k4.const_mul 2).const_sub (‖mult (fun κ => g (u κ)) f‖ ^ 2)).add k3).sqrt
  rw [show ‖mult (fun κ => g (u κ)) f‖ ^ 2 - 2 * ‖mult (fun κ => g (u κ)) f‖ ^ 2 + ‖mult (fun κ => g (u κ)) f‖ ^ 2 = 0 by ring, Real.sqrt_zero] at k5
  refine k5.congr fun n => ?_
  have e3 := norm_sub_sq (𝕜 := ℂ) (mult (fun κ => ph (-Θ n κ)) (mult (fun κ => g (u κ)) f)) (atPlace g (T n) (mult (fun κ => ph (-Θ n κ)) f))
  rw [norm_mult_ph (θ := fun κ => -Θ n κ) (cΘ n).neg] at e3
  rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (mult _ _ - _)), e3]
  rfl

end Place

end PhyslibColdAtoms.Scattering
