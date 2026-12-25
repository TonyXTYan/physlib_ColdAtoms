/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CountAtAllTimes
import PhyslibColdAtoms.Scattering.RadialFlight

/-!
# The start of a collision fixes the whole flight

## Overview

`IsFlight` says what a solution of the equation of motion of two atoms is, without any reference to the
exact scattering waves. Each partial wave of a solution solves its own radial equation in time, and
`RadialFlight` shows that it is fixed by its start. So two solutions that agree at one time agree at all
times, and it is enough that they approach each other long before the collision or long after it. The packet
of exact waves is a solution, so it is the only one with its start.

## Key results

* `LongTail.IsFlight` : a solution of the equation of motion.
* `LongTail.IsFlight.isRadialFlight` : its partial waves in time.
* `LongTail.IsFlight.eq_of_start` : **two solutions that agree at one time agree at all times**.
* `LongTail.IsFlight.eq_of_tendsto_atBot`, `eq_of_tendsto_atTop` : the same for long before and long after.
* `LongTail.isFlight_packet` : the packet of exact waves is a solution.
* `LongTail.IsFlight.eq_packet` : **no other solution has the same start as the packet**.
* `LongTail.IsFlight.eq_packet_of_free` : **the free packet long before the collision fixes the whole
  flight**.

## Hypotheses

The potential is bounded beyond the core. For the packet, `|U| ≤ D/r⁶` from some distance on, and its momenta
lie in a bounded range away from zero. A solution is continuous beyond the core, `|x| Ψ` vanishes at the core
evenly over any stretch of time, and it holds a bounded number of atoms over any stretch of time. It needs no
derivative in space, and no bound on its energy. That every start has a solution is shown in
`MeanFlight`, in the mean square. Not every solution is a packet of exact waves: two bound atoms are not.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff

/-- **A solution of the equation of motion** of the two atoms, `i ∂Ψ/∂t = c (-Δ + U) Ψ` beyond the core,
with `c = ħ/2m_r`. It is continuous there, `|x| Ψ` vanishes at the core, it holds a bounded number of atoms
over any stretch of time, and the equation holds on average over smooth functions `ζ`. -/
structure LongTail.IsFlight (L : LongTail) (c : ℝ) (Ψ : ℝ → Space3 → ℂ) : Prop where
  continuousOn : ContinuousOn (fun p : ℝ × Space3 => Ψ p.1 p.2) (univ ×ˢ {x | L.core < ‖x‖})
  core : ∀ s T ε, 0 < ε → ∀ᶠ x : Space3 in comap norm (𝓝[>] L.core), ∀ t ∈ Icc s T, ‖x‖ * ‖Ψ t x‖ ≤ ε
  atoms : ∀ s T, ∃ M, ∀ t ∈ Icc s T, IntegrableOn (fun x => ‖Ψ t x‖ ^ 2) {x | L.core < ‖x‖} ∧
    ∫ x in {x | L.core < ‖x‖}, ‖Ψ t x‖ ^ 2 ≤ M
  equation : ∀ ζ, IsTestInSpace L.core ζ → ∀ t, HasDerivAt (fun t => ∫ x, ζ x • Ψ t x)
    (-(Complex.I * c) * ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • Ψ t x) t

/-- The part of a wave along `P_l` about the axis `m`, times the distance. -/
noncomputable def partOf (l : ℕ) (m : Direction) (φ : Space3 → ℂ) (r : ℝ) : ℂ :=
  r * ∫ n : Direction, φ (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle

/-- The mean of a square is at least the square of the mean. -/
lemma sq_norm_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℂ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 := norm_integral_le_integral_norm (μ := μ) f
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, ‖f x‖ ∂μ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = μ.real univ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ measureReal_nonneg
  rw [← hm] at h1
  rw [← hA]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  have h2 : ∀ s : ℝ, 0 ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) - 2 * s * m + A * s ^ 2 := fun s => by
    have h3 : 0 ≤ ∫ x, (‖f x‖ - s) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (‖f x‖ - s) ^ 2 = ‖f x‖ ^ 2 - 2 * s * ‖f x‖ + s ^ 2 := fun x => by ring
    simp only [e] at h3
    have i1 : Integrable (fun x => ‖f x‖ ^ 2 - 2 * s * ‖f x‖) μ := hf2.sub (hf.norm.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub hf2 (hf.norm.const_mul _),
      integral_const_mul, ← hm, integral_const, smul_eq_mul, ← hA] at h3
    exact h3
  rcases eq_or_lt_of_le hA0 with h0 | hpos
  · have h4 : μ = 0 := by
      rw [← h0] at hA
      exact Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 hA.symm)
    rw [hm, h4]; simp
  · have h5 := mul_nonneg hA0 (h2 (m / A))
    have h6 : A * ((∫ x, ‖f x‖ ^ 2 ∂μ) - 2 * (m / A) * m + A * (m / A) ^ 2) = A * (∫ x, ‖f x‖ ^ 2 ∂μ) - m ^ 2 := by
      field_simp; ring
    linarith

section Part

variable {c : ℝ} (hc : 0 ≤ c) {φ : Space3 → ℂ}
include hc

omit hc in
lemma continuous_legendre_axis (l : ℕ) (m : Direction) :
    Continuous fun n : Direction => ((legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp ((continuous_legendre l).comp (continuous_inner_direction _))

omit hc in
lemma norm_legendre_axis_le (l : ℕ) (m n : Direction) :
    ‖((legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact abs_legendre_le_one l (abs_inner_directions_le n m)

/-- An average against `κ(r)/r P_l` is an average of the partial wave against `κ`. -/
lemma integral_shape (l : ℕ) (m : Direction) {κ : ℝ → ℝ} (hκ : ∀ r, r ≤ c → κ r = 0)
    (hi : Integrable fun x => (κ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x)) • φ x) :
    ∫ x, (κ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x)) • φ x = ∫ r, κ r • partOf l m φ r := by
  have e0 : ∫ r in Ioi (0 : ℝ), κ r • partOf l m φ r = ∫ r, κ r • partOf l m φ r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r (hr : r ∉ Ioi (0 : ℝ)) => by
      rw [hκ r ((not_lt.1 hr).trans hc), zero_smul]
  rw [integral_space_eq hi, ← e0]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have e : ∀ n : Direction, (κ ‖r • (n : Space3)‖ * ‖r • (n : Space3)‖⁻¹ *
      legendre l (cosAngle (m : Space3) (r • (n : Space3)))) • φ (r • (n : Space3)) =
      ((κ r * r⁻¹ : ℝ) : ℂ) * (φ (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ)) := fun n => by
    simp only [cosAngle_smul m n hr, norm_smul, norm_direction, Real.norm_of_nonneg hr.le, mul_one, Complex.real_smul]
    push_cast; ring
  simp only [e, integral_const_mul, partOf, Complex.real_smul]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  push_cast
  field_simp

/-- The size of a partial wave. -/
lemma sq_norm_partOf_le (hφ : ContinuousOn φ {x | c < ‖x‖}) (l : ℕ) (m : Direction) {r : ℝ} (hr : c < r) :
    ‖partOf l m φ r‖ ^ 2 ≤ 4 * Real.pi * (r ^ 2 * ∫ n : Direction, ‖φ (r • (n : Space3))‖ ^ 2 ∂solidAngle) := by
  have hr0 : 0 < r := hc.trans_lt hr
  have hφr : Continuous fun n : Direction => φ (r • (n : Space3)) := by
    refine hφ.comp_continuous (continuous_subtype_val.const_smul r) fun n => ?_
    rw [mem_ofPred_eq, norm_smul, norm_direction, Real.norm_of_nonneg hr0.le, mul_one]; exact hr
  have c1 := hφr.mul (continuous_legendre_axis l m)
  have h1 := sq_norm_integral_le (μ := solidAngle) (integrable_direction c1)
    (integrable_direction (g := fun n => ‖φ (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ)‖ ^ 2)
      (c1.norm.pow 2))
  rw [solidAngle_univ] at h1
  have h2 : ∫ n : Direction, ‖φ (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ)‖ ^ 2 ∂solidAngle ≤
      ∫ n : Direction, ‖φ (r • (n : Space3))‖ ^ 2 ∂solidAngle := by
    refine integral_mono (integrable_direction (g := fun n => ‖φ (r • (n : Space3)) *
      (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ)‖ ^ 2) (c1.norm.pow 2))
      (integrable_direction (g := fun n => ‖φ (r • (n : Space3))‖ ^ 2) (hφr.norm.pow 2)) fun n => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_legendre_axis_le l m n)
  rw [partOf, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  calc r ^ 2 * _ ≤ r ^ 2 * (4 * Real.pi * ∫ n : Direction, ‖φ (r • (n : Space3))‖ ^ 2 ∂solidAngle) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

omit hc in
lemma integrable_test {ζ : Space3 → ℝ} (hζ : IsTestInSpace c ζ) (hφ : ContinuousOn φ {x | c < ‖x‖}) :
    Integrable fun x => ζ x • φ x := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ζ) fun x hx => ?_).1
    ((hζ.smooth.continuous.continuousOn.smul (hφ.mono hζ.beyond)).integrableOn_compact hζ.compact)
  by_contra h2
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport h2, zero_smul])

/-- An integral beyond the core, over the directions and the distance. -/
lemma integral_beyond {g : Space3 → ℝ} (hg : IntegrableOn g {x | c < ‖x‖}) :
    IntegrableOn (fun r : ℝ => r ^ 2 * ∫ n : Direction, g (r • (n : Space3)) ∂solidAngle) (Ioi c) ∧
      ∫ r in Ioi c, r ^ 2 * ∫ n : Direction, g (r • (n : Space3)) ∂solidAngle = ∫ x in {x | c < ‖x‖}, g x := by
  have ho := LongTail.measurableSet_beyond c
  have hi : Integrable ({x : Space3 | c < ‖x‖}.indicator g) := (integrable_indicator_iff ho).2 hg
  have hin : ∀ r : ℝ, 0 < r → ∀ n : Direction, (r • (n : Space3) ∈ {x : Space3 | c < ‖x‖} ↔ c < r) := fun r hr n => by
    rw [mem_ofPred_eq, norm_smul, norm_direction, Real.norm_of_nonneg hr.le, mul_one]
  have e1 : ∀ r ∈ Ioi c, r ^ 2 • ∫ n : Direction, {x : Space3 | c < ‖x‖}.indicator g (r • (n : Space3)) ∂solidAngle =
      r ^ 2 * ∫ n : Direction, g (r • (n : Space3)) ∂solidAngle := fun r (hr : c < r) => by
    rw [smul_eq_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun n => indicator_of_mem ((hin r (hc.trans_lt hr) n).2 hr) g)
  have h1 := integrableOn_directions hi
  refine ⟨(h1.mono_set (Ioi_subset_Ioi hc)).congr_fun e1 measurableSet_Ioi, ?_⟩
  rw [← integral_indicator ho, integral_space_eq hi, ← setIntegral_congr_fun measurableSet_Ioi e1]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hc) fun r hr => ?_).symm
  have h2 : ∀ n : Direction, {x : Space3 | c < ‖x‖}.indicator g (r • (n : Space3)) = 0 := fun n =>
    indicator_of_notMem (fun h => hr.2 ((hin r hr.1 n).1 h)) g
  simp only [h2, integral_zero, smul_zero]

/-- A partial wave holds at most `4π` times the atoms of the whole wave. -/
lemma integral_sq_partOf_le (hφ : ContinuousOn φ {x | c < ‖x‖}) (hφ2 : IntegrableOn (fun x => ‖φ x‖ ^ 2) {x | c < ‖x‖})
    (l : ℕ) (m : Direction) (hcont : ContinuousOn (partOf l m φ) (Ioi c)) :
    IntegrableOn (fun r => ‖partOf l m φ r‖ ^ 2) (Ioi c) ∧
      ∫ r in Ioi c, ‖partOf l m φ r‖ ^ 2 ≤ 4 * Real.pi * ∫ x in {x | c < ‖x‖}, ‖φ x‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := integral_beyond hc hφ2
  have hle : ∀ r ∈ Ioi c, ‖partOf l m φ r‖ ^ 2 ≤
      4 * Real.pi * (r ^ 2 * ∫ n : Direction, ‖φ (r • (n : Space3))‖ ^ 2 ∂solidAngle) := fun r hr =>
    sq_norm_partOf_le hc hφ l m hr
  have h3 : IntegrableOn (fun r => ‖partOf l m φ r‖ ^ 2) (Ioi c) := by
    refine Integrable.mono' (h1.const_mul (4 * Real.pi)) ((hcont.norm.pow 2).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle r hr
  refine ⟨h3, (setIntegral_mono_on h3 (h1.const_mul _) measurableSet_Ioi hle).trans ?_⟩
  rw [integral_const_mul, h2]

end Part

namespace LongTail

variable {L : LongTail} {c : ℝ} {Ψ Ψ' : ℝ → Space3 → ℂ}

lemma locallyIntegrableOn_radial (l : ℕ) : LocallyIntegrableOn (fun r => l * (l + 1) / r ^ 2 + L.U r) (Ioi L.core) := by
  refine LocallyIntegrableOn.add ?_ ?_
  · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    exact ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
      fun r hr => pow_ne_zero 2 (L.core_nonneg.trans_lt hr).ne'
  · refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine (locallyIntegrable_const L.bound).mono L.boundedBy.meas.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    exact (L.boundedBy.abs_le r).trans (le_abs_self _)

lemma radial_lower (l : ℕ) (r : ℝ) : -L.bound ≤ l * (l + 1) / r ^ 2 + L.U r := by
  have h1 : 0 ≤ (l : ℝ) * (l + 1) / r ^ 2 := by positivity
  linarith [(abs_le.1 (L.boundedBy.abs_le r)).1]

namespace IsFlight

lemma continuousOn_place (h : L.IsFlight c Ψ) (t : ℝ) : ContinuousOn (Ψ t) {x | L.core < ‖x‖} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.continuousOn.comp_continuous (f := fun x : {x : Space3 | L.core < ‖x‖} => (t, (x : Space3)))
    (continuous_const.prodMk continuous_subtype_val) fun x => ⟨mem_univ _, x.2⟩

/-- The difference of two solutions is a solution. -/
theorem sub (h : L.IsFlight c Ψ) (h' : L.IsFlight c Ψ') : L.IsFlight c fun t x => Ψ t x - Ψ' t x where
  continuousOn := h.continuousOn.sub h'.continuousOn
  core s T ε hε := by
    filter_upwards [h.core s T (ε / 2) (by positivity), h'.core s T (ε / 2) (by positivity)] with x h1 h2 t ht
    calc ‖x‖ * ‖Ψ t x - Ψ' t x‖ ≤ ‖x‖ * (‖Ψ t x‖ + ‖Ψ' t x‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ ε := by linarith [h1 t ht, h2 t ht]
  atoms s T := by
    obtain ⟨M, hM⟩ := h.atoms s T
    obtain ⟨M', hM'⟩ := h'.atoms s T
    refine ⟨2 * M + 2 * M', fun t ht => ?_⟩
    obtain ⟨i1, l1⟩ := hM t ht
    obtain ⟨i2, l2⟩ := hM' t ht
    have h1 : ∀ x, ‖Ψ t x - Ψ' t x‖ ^ 2 ≤ 2 * ‖Ψ t x‖ ^ 2 + 2 * ‖Ψ' t x‖ ^ 2 := fun x => by
      have := norm_sub_le (Ψ t x) (Ψ' t x)
      nlinarith [sq_nonneg (‖Ψ t x‖ - ‖Ψ' t x‖), norm_nonneg (Ψ t x - Ψ' t x)]
    have i3 : IntegrableOn (fun x => 2 * ‖Ψ t x‖ ^ 2 + 2 * ‖Ψ' t x‖ ^ 2) {x | L.core < ‖x‖} :=
      (i1.const_mul 2).add (i2.const_mul 2)
    have i4 : IntegrableOn (fun x => ‖Ψ t x - Ψ' t x‖ ^ 2) {x | L.core < ‖x‖} := by
      refine Integrable.mono' i3 ((((h.continuousOn_place t).sub (h'.continuousOn_place t)).norm.pow 2).aestronglyMeasurable
        (measurableSet_beyond _)) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h1 x
    refine ⟨i4, (integral_mono i4 i3 h1).trans ?_⟩
    rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    linarith
  equation ζ hζ t := by
    have i1 := fun t => integrable_test hζ (h.continuousOn_place t)
    have i2 := fun t => integrable_test hζ (h'.continuousOn_place t)
    have i3 : ∀ {φ : Space3 → ℂ}, ContinuousOn φ {x | L.core < ‖x‖} →
        Integrable fun x => (L.U ‖x‖ * ζ x - (Δ ζ) x) • φ x := fun hφ =>
      (hζ.integrable L.boundedBy hφ).neg.congr (ae_of_all _ fun x => by
        simp only [Pi.neg_apply]; rw [← neg_smul, neg_sub])
    have e1 : ∀ t, ∫ x, ζ x • (Ψ t x - Ψ' t x) = (∫ x, ζ x • Ψ t x) - ∫ x, ζ x • Ψ' t x := fun t => by
      simp only [smul_sub]; exact integral_sub (i1 t) (i2 t)
    have e2 : ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • (Ψ t x - Ψ' t x) =
        (∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • Ψ t x) - ∫ x, (L.U ‖x‖ * ζ x - (Δ ζ) x) • Ψ' t x := by
      simp only [smul_sub]; exact integral_sub (i3 (h.continuousOn_place t)) (i3 (h'.continuousOn_place t))
    simp only [e1]
    rw [e2, mul_sub]
    exact (h.equation ζ hζ t).sub (h'.equation ζ hζ t)

/-- **Each partial wave of a solution is a solution of its radial equation in time.** -/
theorem isRadialFlight (h : L.IsFlight c Ψ) (l : ℕ) (m : Direction) :
    IsRadialFlight (fun r => l * (l + 1) / r ^ 2 + L.U r) L.core c fun t => partOf l m (Ψ t) := by
  have hc0 := L.core_nonneg
  have hcont : ContinuousOn (fun p : ℝ × ℝ => partOf l m (Ψ p.1) p.2) (univ ×ˢ Ioi L.core) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : LocallyCompactSpace (univ ×ˢ Ioi L.core : Set (ℝ × ℝ)) := (isOpen_univ.prod isOpen_Ioi).locallyCompactSpace
    have h1 : Continuous fun p : (univ ×ˢ Ioi L.core : Set (ℝ × ℝ)) => ∫ n : Direction, Ψ (p : ℝ × ℝ).1 ((p : ℝ × ℝ).2 • (n : Space3)) *
        (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle := by
      have h2 := continuous_parametric_integral_of_continuous (μ := solidAngle)
        (f := fun (p : (univ ×ˢ Ioi L.core : Set (ℝ × ℝ))) (n : Direction) => Ψ (p : ℝ × ℝ).1 ((p : ℝ × ℝ).2 • (n : Space3)) *
          ((legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) : ℂ)) (s := univ) ?_ isCompact_univ
      · simpa only [Measure.restrict_univ] using h2
      · refine Continuous.mul ?_ ((continuous_legendre_axis l m).comp continuous_snd)
        have c1 : Continuous fun y : (univ ×ˢ Ioi L.core : Set (ℝ × ℝ)) × Direction => (y.1 : ℝ × ℝ) :=
          continuous_subtype_val.comp continuous_fst
        refine h.continuousOn.comp_continuous ((continuous_fst.comp c1).prodMk
          ((continuous_snd.comp c1).smul (continuous_subtype_val.comp continuous_snd))) fun y => ⟨mem_univ _, ?_⟩
        have hr : L.core < (y.1 : ℝ × ℝ).2 := y.1.2.2
        change L.core < ‖(y.1 : ℝ × ℝ).2 • (y.2 : Space3)‖
        rw [norm_smul, norm_direction, Real.norm_of_nonneg (hc0.trans_lt hr).le, mul_one]
        exact hr
    exact (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)).mul h1
  have hplace : ∀ t, ContinuousOn (partOf l m (Ψ t)) (Ioi L.core) := fun t => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcont.comp_continuous (f := fun r : Ioi L.core => (t, (r : ℝ)))
      (continuous_const.prodMk continuous_subtype_val) fun r => ⟨mem_univ _, r.2⟩
  refine ⟨hcont, fun s T ε hε => ?_, fun s T => ?_, fun τ hτ t => ?_⟩
  · have h1 := h.core s T (ε / (4 * Real.pi)) (by positivity)
    rw [eventually_comap] at h1
    filter_upwards [h1, self_mem_nhdsWithin] with r hr hcr t ht
    have hr0 : 0 < r := hc0.trans_lt hcr
    rw [partOf, ← integral_const_mul]
    refine (norm_integral_le_of_norm_le_const (C := ε / (4 * Real.pi)) (ae_of_all _ fun n => ?_)).trans ?_
    · have hn : ‖r • (n : Space3)‖ = r := by
        rw [norm_smul, norm_direction, Real.norm_of_nonneg hr0.le, mul_one]
      have h2 := hr _ hn t ht
      rw [hn] at h2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_mul, ← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (norm_legendre_axis_le l m n)).trans h2
    · rw [solidAngle_univ]
      exact le_of_eq (by field_simp)
  · obtain ⟨M, hM⟩ := h.atoms s T
    refine ⟨4 * Real.pi * M, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := integral_sq_partOf_le hc0 (h.continuousOn_place t) (hM t ht).1 l m (hplace t)
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (hM t ht).2 (by positivity))⟩
  · have hζ := hτ.inSpace hc0 l m
    have h1 := h.equation _ hζ t
    have hz : ∀ r, r ≤ L.core → τ r = 0 := fun r hr =>
      image_eq_zero_of_notMem_tsupport fun h => absurd (hτ.beyond h) (not_lt.2 hr)
    have hz2 : ∀ r, r ≤ L.core → deriv (deriv τ) r = 0 := fun r hr =>
      image_eq_zero_of_notMem_tsupport fun h => absurd (hτ.derivative.derivative.beyond h) (not_lt.2 hr)
    have e1 := fun t => integral_shape hc0 l m hz (integrable_test hζ (h.continuousOn_place t))
    have h0 : ∀ᵐ x : Space3, x ≠ 0 := by rw [ae_iff]; simp
    have e2 : (fun x : Space3 => (L.U ‖x‖ * (τ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x)) -
        (Δ fun x : Space3 => τ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x)) x) • Ψ t x) =ᵐ[volume]
        fun x => (((l * (l + 1) / ‖x‖ ^ 2 + L.U ‖x‖) * τ ‖x‖ - deriv (deriv τ) ‖x‖) * ‖x‖⁻¹ *
          legendre l (cosAngle (m : Space3) x)) • Ψ t x := by
      filter_upwards [h0] with x hx
      rw [hτ.laplacian_inSpace l m hx]
      congr 1; ring
    have i2 := ((hζ.integrable L.boundedBy (h.continuousOn_place t)).neg.congr (ae_of_all _ fun x => by
      simp only [Pi.neg_apply]; rw [← neg_smul, neg_sub])).congr e2
    have e3 := integral_shape hc0 l m (κ := fun r => (l * (l + 1) / r ^ 2 + L.U r) * τ r - deriv (deriv τ) r)
      (fun r hr => by simp only [hz r hr, hz2 r hr, mul_zero, sub_zero]) i2
    rw [integral_congr_ae e2, e3] at h1
    simp only [e1] at h1
    exact h1

/-- A wave without partial waves is zero. -/
private lemma eq_zero_of_parts (h : L.IsFlight c Ψ) {t : ℝ} (h0 : ∀ l m r, L.core < r → partOf l m (Ψ t) r = 0)
    {x : Space3} (hx : L.core < ‖x‖) : Ψ t x = 0 := by
  have hx0 : ‖x‖ ≠ 0 := (L.core_nonneg.trans_lt hx).ne'
  have h1 := eq_zero_of_integral_legendre (continuous_shell (h.continuousOn_place t) hx) fun l m =>
    (mul_eq_zero.1 (h0 l m _ hx)).resolve_left (Complex.ofReal_ne_zero.2 hx0)
  have h2 := congrFun h1 ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx0]⟩
  simpa [smul_smul, hx0] using h2

/-- **Two solutions that agree at one time agree at all times.** -/
theorem eq_of_start (h : L.IsFlight c Ψ) (h' : L.IsFlight c Ψ') (hc : c ≠ 0) {a : ℝ}
    (h0 : ∀ x, L.core < ‖x‖ → Ψ a x = Ψ' a x) (t : ℝ) {x : Space3} (hx : L.core < ‖x‖) : Ψ t x = Ψ' t x := by
  refine sub_eq_zero.1 ((h.sub h').eq_zero_of_parts (t := t) (fun l m r hr => ?_) hx)
  refine ((h.sub h').isRadialFlight l m).eq_zero_of_start hc (locallyIntegrableOn_radial l)
    (fun r _ => radial_lower l r) (a := a) (fun r hr => ?_) t hr
  have h1 : ∀ n : Direction, Ψ a (r • (n : Space3)) - Ψ' a (r • (n : Space3)) = 0 := fun n => by
    refine sub_eq_zero.2 (h0 _ ?_)
    rw [norm_smul, norm_direction, Real.norm_of_nonneg (L.core_nonneg.trans_lt hr).le, mul_one]; exact hr
  simp only [partOf, h1, zero_mul, integral_zero, mul_zero]

/-- **Two solutions that come as close as you like at some times agree at all times.** -/
theorem eq_of_close (h : L.IsFlight c Ψ) (h' : L.IsFlight c Ψ') (hc : c ≠ 0)
    (hs : ∀ η, 0 < η → ∃ s, ∀ t ∈ Icc s (s + 1), ∫ x in {x | L.core < ‖x‖}, ‖Ψ t x - Ψ' t x‖ ^ 2 ≤ η)
    (t : ℝ) {x : Space3} (hx : L.core < ‖x‖) : Ψ t x = Ψ' t x := by
  have hd := h.sub h'
  refine sub_eq_zero.1 (hd.eq_zero_of_parts (t := t) (fun l m r hr => ?_) hx)
  have hr' := hd.isRadialFlight l m
  refine hr'.eq_zero_of_small hc (locallyIntegrableOn_radial l) (fun r _ => radial_lower l r) (fun η hη => ?_) t hr
  obtain ⟨s, hs⟩ := hs (η / (4 * Real.pi)) (by positivity)
  obtain ⟨M, hM⟩ := hd.atoms s (s + 1)
  refine ⟨s, fun t ht => ?_⟩
  refine (integral_sq_partOf_le L.core_nonneg (hd.continuousOn_place t) (hM t ht).1 l m (hr'.continuousOn_place t)).2.trans ?_
  calc _ ≤ 4 * Real.pi * (η / (4 * Real.pi)) := mul_le_mul_of_nonneg_left (hs t ht) (by positivity)
    _ = η := by field_simp

/-- **Two solutions that approach each other long before the collision agree at all times.** -/
theorem eq_of_tendsto_atBot (h : L.IsFlight c Ψ) (h' : L.IsFlight c Ψ') (hc : c ≠ 0)
    (hs : Tendsto (fun t => ∫ x in {x | L.core < ‖x‖}, ‖Ψ t x - Ψ' t x‖ ^ 2) atBot (𝓝 0))
    (t : ℝ) {x : Space3} (hx : L.core < ‖x‖) : Ψ t x = Ψ' t x := by
  refine h.eq_of_close h' hc (fun η hη => ?_) t hx
  obtain ⟨N, hN⟩ := eventually_atBot.1 (hs.eventually_lt_const hη)
  exact ⟨N - 1, fun t ht => (hN t (by linarith [ht.2])).le⟩

/-- **Two solutions that approach each other long after the collision agree at all times.** -/
theorem eq_of_tendsto_atTop (h : L.IsFlight c Ψ) (h' : L.IsFlight c Ψ') (hc : c ≠ 0)
    (hs : Tendsto (fun t => ∫ x in {x | L.core < ‖x‖}, ‖Ψ t x - Ψ' t x‖ ^ 2) atTop (𝓝 0))
    (t : ℝ) {x : Space3} (hx : L.core < ‖x‖) : Ψ t x = Ψ' t x := by
  refine h.eq_of_close h' hc (fun η hη => ?_) t hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually_lt_const hη)
  exact ⟨N, fun t ht => (hN t ht.1).le⟩

end IsFlight

section Packet

variable {φ : Space3 → ℂ} {D R k₁ k₂ : ℝ}
  (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (h : IsPacket k₁ k₂ φ) (hc : 0 < c)
include hR hD h

/-- The packet is continuous in the time and the place together. -/
lemma continuousOn_packet_time : ContinuousOn (fun p : ℝ × Space3 => L.packet φ c p.1 p.2) (univ ×ˢ {x | L.core < ‖x‖}) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  have hx' : L.core < ‖x‖ := hx
  obtain ⟨a, ha1, ha2⟩ := exists_between hx'
  obtain ⟨B, hB0, hB⟩ := exists_wave_bound hR hD h ha1
  have ho : IsOpen {x : Space3 | L.core < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hev : ∀ᶠ p : ℝ × Space3 in 𝓝 (t, x), a < ‖p.2‖ :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds ha2
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (F := fun (p : ℝ × Space3) K => energyPhase c p.1 ‖K‖ *
    (φ K * L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) p.2)) (bound := fun K => B * ‖φ K‖) ?_ ?_ (h.integrable.norm.const_mul _) ?_
  · filter_upwards [hev] with p hp
    exact (h.integrable_phase (continuousOn_waveInSpace_vector hR hD h (ha1.trans hp))).aestronglyMeasurable
  · filter_upwards [hev] with p hp
    refine ae_of_all _ fun K => ?_
    rw [norm_mul, norm_energyPhase, one_mul, norm_mul]
    by_cases hK : K ∈ shell k₁ k₂
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB K hK _ hp.le) (norm_nonneg _)
    · rw [h.range K hK]; simp
  · refine ae_of_all _ fun K => ?_
    have c1 : Continuous fun p : ℝ × Space3 => energyPhase c p.1 ‖K‖ := by unfold energyPhase; fun_prop
    by_cases hK : K ∈ shell k₁ k₂
    · obtain ⟨hk0, he⟩ := shell_facts h.pos hK
      have c2 := ((isScatteringWave_waveInSpace hR hD hk0 he).continuousOn.continuousAt (ho.mem_nhds hx')).comp
        (f := fun p : ℝ × Space3 => p.2) (x := (t, x)) continuous_snd.continuousAt
      exact c1.continuousAt.mul (continuousAt_const.mul c2)
    · simp only [h.range K hK, zero_mul, mul_zero]; exact continuousAt_const

include hc

/-- **The packet of exact waves is a solution of the equation of motion.** -/
theorem isFlight_packet : L.IsFlight c (L.packet φ c) where
  continuousOn := continuousOn_packet_time hR hD h
  core s T ε hε := by
    filter_upwards [packet_core_uniform hR hD h hε] with x hx t _ using hx c t
  atoms s T := by
    refine ⟨(2 * Real.pi) ^ 3 * ∫ K, ‖φ K‖ ^ 2, fun t _ => ?_⟩
    have ho := measurableSet_beyond L.core
    have e : (fun x => ‖L.wholePacket φ c t x‖ ^ 2) = {x : Space3 | L.core < ‖x‖}.indicator fun x => ‖L.packet φ c t x‖ ^ 2 := by
      funext x
      by_cases hx : x ∈ {x : Space3 | L.core < ‖x‖}
      · rw [wholePacket, indicator_of_mem hx, indicator_of_mem hx]
      · rw [wholePacket, indicator_of_notMem hx, indicator_of_notMem hx]; simp
    have h1 := (memLp_two_iff_integrable_sq_norm (memLp_wholePacket hR hD h t).aestronglyMeasurable).1 (memLp_wholePacket (c := c) hR hD h t)
    rw [e, integrable_indicator_iff ho] at h1
    refine ⟨h1, le_of_eq ?_⟩
    rw [← integral_indicator ho, ← e]
    exact integral_norm_sq_wholePacket hR hD h hc t
  equation ζ hζ t := packet_equation hR hD h hζ t

/-- **No other solution has the same start**: a solution that agrees with the packet at one time is the
packet at all times. -/
theorem IsFlight.eq_packet {Ψ : ℝ → Space3 → ℂ} (hΨ : L.IsFlight c Ψ) {a : ℝ}
    (h0 : ∀ x, L.core < ‖x‖ → Ψ a x = L.packet φ c a x) (t : ℝ) {x : Space3} (hx : L.core < ‖x‖) :
    Ψ t x = L.packet φ c t x :=
  hΨ.eq_of_start (isFlight_packet hR hD h hc) hc.ne' h0 t hx

/-- **The free packet long before the collision fixes the whole flight**: a solution that starts as the
free packet with the amplitudes `φ` is the packet of exact waves with these amplitudes. -/
theorem IsFlight.eq_packet_of_free {Ψ : ℝ → Space3 → ℂ} (hΨ : L.IsFlight c Ψ)
    (h0 : Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖}, ‖Ψ t x - freePacket φ c t x‖ ^ 2) atBot (𝓝 0))
    (t : ℝ) {x : Space3} (hx : L.core < ‖x‖) : Ψ t x = L.packet φ c t x := by
  have hP := isFlight_packet hR hD h hc
  refine hΨ.eq_of_tendsto_atBot hP hc.ne' ?_ t hx
  have h1 := (h0.const_mul 2).add ((packet_before hR hD h hc).const_mul 2)
  rw [mul_zero, add_zero] at h1
  have ho := measurableSet_beyond L.core
  have hm : ∀ {Ψ : ℝ → Space3 → ℂ}, L.IsFlight c Ψ → ∀ t, MemLp (Ψ t) 2 (volume.restrict {x : Space3 | L.core < ‖x‖}) :=
    fun hΨ t => by
      obtain ⟨M, hM⟩ := hΨ.atoms t t
      exact (memLp_two_iff_integrable_sq_norm ((hΨ.continuousOn_place t).aestronglyMeasurable ho)).2 (hM t ⟨le_rfl, le_rfl⟩).1
  have hf : ∀ t, MemLp (freePacket φ c t) 2 (volume.restrict {x : Space3 | L.core < ‖x‖}) := fun t =>
    (memLp_freePacket h t).restrict _
  have sqi : ∀ {f : Space3 → ℂ}, MemLp f 2 (volume.restrict {x : Space3 | L.core < ‖x‖}) →
      Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict {x : Space3 | L.core < ‖x‖}) := fun hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  refine squeeze_zero (fun t => integral_nonneg fun x => sq_nonneg _) (fun t => ?_) h1
  have i1 := sqi ((hm hΨ t).sub (hf t))
  have i2 := sqi ((hm hP t).sub (hf t))
  have i3 := sqi ((hm hΨ t).sub (hm hP t))
  simp only [Pi.sub_apply] at i1 i2 i3
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
  have h2 : Ψ t x - L.packet φ c t x = (Ψ t x - freePacket φ c t x) - (L.packet φ c t x - freePacket φ c t x) := by ring
  have h3 := norm_sub_le (Ψ t x - freePacket φ c t x) (L.packet φ c t x - freePacket φ c t x)
  rw [← h2] at h3
  dsimp only
  nlinarith [sq_nonneg (‖Ψ t x - freePacket φ c t x‖ - ‖L.packet φ c t x - freePacket φ c t x‖),
    norm_nonneg (Ψ t x - L.packet φ c t x)]

end Packet

end LongTail

end PhyslibColdAtoms.Scattering
