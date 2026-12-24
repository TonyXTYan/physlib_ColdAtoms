/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.AxisVirial
import PhyslibColdAtoms.TimeOfFlight.CondensateExpansion
import PhyslibColdAtoms.TimeOfFlight.MomentEquations

/-!
# What the quantum pressure does to a released condensate

## Overview

`TimeOfFlight/CondensateExpansion` drops the quantum pressure and finds a cloud that only changes its
scale. Here it is kept. Let `φ` be a state of lowest Gross-Pitaevskii energy in the trap, and `ψ` the
solution of the Gross-Pitaevskii equation without a trap that starts from `φ`. Let `η` be the energy of
`φ` above the Thomas-Fermi energy `𝓔_TF`; `Condensate/ThomasFermiError` bounds it. Then, at every time
`t ≥ 0` after the release:

* `density_error_released` : `½g ∫ (|ψ|² - n)² ≤ η/G²`, with `n` the density of the scaling solution and
  `G = 1 + (ω_min/ω_max)² (b_W - 1)`, `W` the tightest axis.
* `meanSquare_released` : along each axis the mean square of the position differs from that of the scaling
  solution by a fraction of at most `(2 + √5 L)² η/𝓔_TF`. Here `L` grows with the time but stays below
  `√6 (π/2) ω_max/ω_min`. **So the bound holds for all times at once.**
* `aspectRatio_released` : the same for the aspect ratio, taken as the ratio of the mean squares.
* `tendsto_meanSquare`, `aspectRatio_inverts` : as `N a/a_ho → ∞` in a fixed trap, the scaling solution
  becomes exact for the mean squares, uniformly in time, and **the aspect ratio inverts with the quantum
  pressure included**.

## How

In coordinates that expand with the scaling solution the kinetic energy and the energy above the
Thomas-Fermi value are both positive, and their sum can only fall. This bounds the density. The mean
squares obey exact equations (`TimeOfFlight/Virial`), driven by those same energies
(`TimeOfFlight/MomentEquations`). Nothing is estimated point by point, so the edge of the cloud, where
the quantum pressure of the scaling solution is infinite, needs no special treatment.

## What is assumed

That the minimiser `φ` exists, and that the solution `ψ` exists with the smoothness and fall-off of
`GrossPitaevskii.IsGPSolution`. The Gross-Pitaevskii equation itself is the starting point. The numbers
in the bounds are not optimal. The density bound does not improve on the spreading of the cloud: relative
to `½g ∫ n²` it is of the order `(η/𝓔_TF) b₁b₂b₃/G²`, which grows with time.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open MeasureTheory Filter Topology Finset Constants
open ManyAtoms (partialD gradSq gpEnergy oneBody)
open GrossPitaevskii (IsGPSolution IsMinimiser FiniteEnergy meanSquare outflow axisKinetic interaction)
open ThomasFermi (potential density energy radius IsWave gpGround)

variable {T : HarmonicTrap 3} {g μ : ℝ} {b v : ℝ → Fin 3 → ℝ} {φ : (Fin 3 → ℝ) → ℂ}
  {ψ : ℝ → (Fin 3 → ℝ) → ℂ}

/-! ## A. The expanding cloud as a cloud at rest in a weaker trap -/

variable (T) in
/-- The trap with the frequencies `ωᵢ/(bᵢ √(b₁b₂b₃))`. The expanding cloud has the shape of the
Thomas-Fermi cloud in it, with the chemical potential `μ/(b₁b₂b₃)`. -/
noncomputable def movingTrap (h : IsScaling T.ω b v) (t : ℝ) : HarmonicTrap 3 where
  m := T.m
  ω := fun i => T.ω i / (b t i * √(∏ j, b t j))
  hm := T.hm
  hω := fun i => div_pos (T.hω i) (mul_pos (h.pos t i) (Real.sqrt_pos.2 (h.volume_pos t)))

theorem movingTrap_sq (h : IsScaling T.ω b v) (t : ℝ) (i : Fin 3) :
    (movingTrap T h t).ω i ^ 2 = T.ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j) := by
  change (T.ω i / (b t i * √(∏ j, b t j))) ^ 2 = _
  rw [div_pow, mul_pow, Real.sq_sqrt (h.volume_pos t).le]

theorem potential_movingTrap (h : IsScaling T.ω b v) (t : ℝ) (x : Fin 3 → ℝ) :
    potential (movingTrap T h t) x = potential T (fun i => x i / b t i) / ∏ j, b t j := by
  have hB := (h.volume_pos t).ne'
  rw [potential, potential, mul_div_assoc, sum_div]
  change T.m / 2 * _ = _
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have := (h.pos t i).ne'
  rw [movingTrap_sq]
  field_simp

theorem density_movingTrap (h : IsScaling T.ω b v) (t : ℝ) (x : Fin 3 → ℝ) :
    density (movingTrap T h t) g (μ / ∏ j, b t j) x = expandingDensity T g μ b x t := by
  have hB := h.volume_pos t
  rw [expandingDensity, density, density, potential_movingTrap, ← sub_div, ← zero_div (∏ j, b t j),
    max_div_div_right hB.le, zero_div, div_right_comm]

/-! ## B. The averages of the true cloud -/

/-- The mean square of the Thomas-Fermi cloud along axis `i`. -/
theorem meanSquare_thomasFermi (hg : 0 < g) (hμ : 0 < μ) (i : Fin 3) :
    0 < ∫ x, x i ^ 2 * density T g μ x := by
  have hm := T.hm
  have hw := T.hω i
  have h1 := axis_energy (T := T) hg hμ i
  have h2 : 0 < μ / 7 * ∫ x, density T g μ x := mul_pos (by positivity) (ThomasFermi.number_pos hg hμ)
  rw [← h1] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

/-- And that of the expanding cloud. -/
theorem meanSquare_expanding (h : IsScaling T.ω b v) (t : ℝ) (i : Fin 3) :
    ∫ x : Fin 3 → ℝ, x i ^ 2 * expandingDensity T g μ b x t =
      b t i ^ 2 * ∫ x, x i ^ 2 * density T g μ x := by
  rw [← integral_sq_scaled (h.pos t) (density T g μ) i]
  simp only [expandingDensity, div_eq_inv_mul _ (∏ j, b t j)]

section Release

variable (hg : 0 < g) (hμ : 0 < μ) (h : IsScaling T.ω b v)
  (hψ : IsGPSolution T.m g (fun _ => 0) ψ) (h0 : IsWave T (∫ x, density T g μ x) (ψ 0))

include hψ in
/-- At each time the solution is a wave of finite energy, also with respect to any harmonic trap. -/
theorem isWave_solution (T' : HarmonicTrap 3) (t : ℝ) : IsWave T' (∫ x, ‖ψ 0 x‖ ^ 2) (ψ t) := by
  obtain ⟨C, r, hC, hr, hev⟩ := GrossPitaevskii.below hψ t
  have hb := hev.self_of_nhds
  have hr2 : (2 : ℝ) ≤ r := le_trans (by norm_num) hr.le
  have h1 : ContDiff ℝ 1 (ψ t) :=
    (GrossPitaevskii.contDiff_slice hψ.smooth t).of_le (by norm_num)
  have one : ∀ x : Fin 3 → ℝ, |(1 : ℝ)| ≤ (1 + ‖x‖) ^ 2 := fun x => by
    rw [abs_one]; nlinarith [norm_nonneg x]
  have W := fun (p : (Fin 3 → ℝ) → ℝ) (u : (Fin 3 → ℝ) → ℂ) (cp : Continuous p) (cu : Continuous u)
    (hp : ∀ x, |p x| ≤ (1 + ‖x‖) ^ 2) (hu : ∀ x, ‖u x‖ ≤ C * GrossPitaevskii.falloff r x) =>
      GrossPitaevskii.weighted_integrable hC hr hr2 cp cu cu hp hu hu
  have i2 : Integrable fun x => ‖ψ t x‖ ^ 2 := by
    simpa only [one_mul, real_inner_self_eq_norm_sq] using
      W (fun _ => 1) (ψ t) continuous_const h1.continuous one fun x => (hb x).1
  have ix : ∀ i, Integrable fun x : Fin 3 → ℝ => x i ^ 2 * ‖ψ t x‖ ^ 2 := fun i => by
    simpa only [real_inner_self_eq_norm_sq] using W (fun x => x i ^ 2) (ψ t)
      ((continuous_apply i).pow 2) h1.continuous (fun x => GrossPitaevskii.sq_coord_weight x i)
        fun x => (hb x).1
  refine ⟨h1, ⟨i2, integrable_finsetSum _ fun a _ => ?_, ?_, ?_⟩, ?_⟩
  · simpa only [one_mul, real_inner_self_eq_norm_sq] using W (fun _ => 1) (partialD a (ψ t))
      continuous_const (GrossPitaevskii.continuous_partialD h1 a) one fun x => ((hb x).2.2 a).1
  · refine (integrable_finsetSum univ fun i _ => (ix i).const_mul (T'.m / 2 * T'.ω i ^ 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [potential, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  · refine (i2.bdd_mul (c := C ^ 2) (f := fun x => ‖ψ t x‖ ^ 2)
      (h1.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)).congr
        (Eventually.of_forall fun x => by simp only; ring)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((hb x).1.trans (mul_le_of_le_one_right hC (GrossPitaevskii.falloff_le_one hr x))) 2
  · exact GrossPitaevskii.number_conserved hψ continuous_const t 0

include hg hμ h hψ h0 in
/-- **The density against the scaling solution**: trap and interaction energy in the moving frame are
above the Thomas-Fermi value by at least `½g ∫ (|ψ|² - n)²`. -/
theorem density_le_relPotential (t : ℝ) :
    g / 2 * ∫ x, (‖ψ t x‖ ^ 2 - expandingDensity T g μ b x t) ^ 2 ≤
      relPotential T.ω b T.m (μ / 7 * ∫ x, density T g μ x) (fun t => meanSquare (ψ t))
        (fun t => interaction g (ψ t)) t := by
  have hB := h.volume_pos t
  have hμ' : 0 < μ / ∏ j, b t j := div_pos hμ hB
  set T' := movingTrap T h t with hT'
  have hw := isWave_solution hψ T' t
  have hN : ∫ x, density T' g (μ / ∏ j, b t j) x = ∫ x, density T g μ x := by
    simp only [hT', density_movingTrap]
    exact atoms_expanding h t
  have hw4 : Integrable fun x => (‖ψ t x‖ ^ 2) ^ 2 := by
    refine hw.finite.interaction.congr (Eventually.of_forall fun x => ?_)
    simp only; ring
  have key := ThomasFermi.energy_ge T' hg hμ' (n := fun x => ‖ψ t x‖ ^ 2) (fun _ => sq_nonneg _)
    hw.finite.number hw4 hw.finite.potential (hw.norm_eq.trans (h0.norm_eq.trans hN.symm))
  rw [ThomasFermi.energy_density T' hg hμ', hN] at key
  have e : energy T' g (fun x => ‖ψ t x‖ ^ 2) =
      ∑ i, T.m / 2 * (T.ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j)) * meanSquare (ψ t) i +
        interaction g (ψ t) := by
    have e1 := hw.gpEnergy_axes g
    have e2 := ThomasFermi.gpEnergy_eq hw g
    have e3 : ℏ ^ 2 / (2 * T'.m) * ∫ x, gradSq (ψ t) x = ∑ i, axisKinetic T'.m (ψ t) i := by
      simp only [axisKinetic, ← mul_sum]
      congr 1
      exact integral_finsetSum _ fun i _ => hw.integrable_partialD i
    rw [e1, e3] at e2
    have e4 : ∑ i, T'.m / 2 * T'.ω i ^ 2 * meanSquare (ψ t) i =
        ∑ i, T.m / 2 * (T.ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j)) * meanSquare (ψ t) i := by
      simp only [hT', movingTrap_sq]; rfl
    rw [← e4]
    linarith
  rw [e] at key
  simp only [hT', density_movingTrap] at key
  rw [relPotential]
  refine (le_sub_iff_add_le.2 ((add_comm _ _).trans_le key)).trans (le_of_eq ?_)
  ring

include hg hμ h hψ h0 in
/-- **The averages of the released cloud** obey the moment equations. -/
theorem moments : Moments T.ω b v T.m (μ / 7 * ∫ x, density T g μ x)
    (gpEnergy T.m g (fun _ => 0) (ψ 0)) (fun t => meanSquare (ψ t)) (fun t => outflow T.m (ψ t))
      (fun t => axisKinetic T.m (ψ t)) (fun t => interaction g (ψ t)) where
  dW := fun t i => GrossPitaevskii.hasDerivAt_meanSquare hψ (by norm_num) t i
  dS := fun t i => GrossPitaevskii.hasDerivAt_outflow hψ (by norm_num) t i
  energy := fun t => by
    rw [← GrossPitaevskii.energy_conserved hψ continuous_const t 0, gpEnergy, oneBody]
    have hw := isWave_solution hψ T t
    have e : ∫ x, gradSq (ψ t) x = ∑ i, ∫ x, ‖partialD i (ψ t) x‖ ^ 2 :=
      integral_finsetSum _ fun i _ => hw.integrable_partialD i
    simp only [axisKinetic, interaction, e, mul_sum, zero_mul, integral_zero, add_zero]
  kinetic := fun t i => by
    have hw := isWave_solution hψ T t
    exact GrossPitaevskii.kinetic_moving T.hm (hw.integrable_partialD i) (hw.integrable_sq i)
      (hw.integrable_outflow i) _
  potential := fun t => by
    refine le_trans ?_ (density_le_relPotential hg hμ h hψ h0 t)
    exact mul_nonneg (half_pos hg).le (integral_nonneg fun _ => sq_nonneg _)

include hg hμ h h0 in
/-- At the start the excess is the energy above the Thomas-Fermi energy. -/
theorem excess_zero : excess T.ω b v T.m (μ / 7 * ∫ x, density T g μ x)
    (fun t => meanSquare (ψ t)) (fun t => outflow T.m (ψ t)) (fun t => axisKinetic T.m (ψ t))
      (fun t => interaction g (ψ t)) 0 =
        gpEnergy T.m g (potential T) (ψ 0) - energy T g (density T g μ) := by
  rw [h0.gpEnergy_axes, ThomasFermi.energy_density T hg hμ]
  simp only [excess, relKinetic, relPotential, h.one, h.rest]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three]
  ring

/-! ## C. The bounds, for any wave at the start -/

variable {i₀ j₀ : Fin 3} (hi : ∀ j, T.ω j ≤ T.ω i₀) (hj : ∀ j, T.ω j₀ ≤ T.ω j)

include hg hμ h hψ h0 hi hj in
/-- **The density stays close to the scaling solution**, for any wave at the start:
`½g ∫ (|ψ|² - n)² ≤ η/G²`, with `η` the energy above the Thomas-Fermi energy when the trap is switched
off. -/
theorem density_error_released {t : ℝ} (ht : 0 ≤ t) :
    g / 2 * ∫ x, (‖ψ t x‖ ^ 2 - expandingDensity T g μ b x t) ^ 2 ≤
      (gpEnergy T.m g (potential T) (ψ 0) - energy T g (density T g μ)) /
        (1 + (T.ω j₀ / T.ω i₀) ^ 2 * (b t i₀ - 1)) ^ 2 := by
  have hM := moments hg hμ h hψ h0
  have hC := h.comparison T.hω hi hj
  have h1 := hM.excess_le h T.hm ht hC
  rw [excess_zero hg hμ h h0] at h1
  have hG := hC.G_pos t ht
  change 0 < 1 + (T.ω j₀ / T.ω i₀) ^ 2 * (b t i₀ - 1) at hG
  rw [le_div_iff₀ (pow_pos hG 2)]
  refine le_trans ?_ h1
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ((density_le_relPotential hg hμ h hψ h0 t).trans ?_) (sq_nonneg _)
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => hM.relKinetic_nonneg t i)

end Release

/-! ## D. A condensate released from its ground state -/

/-- `ψ` is the flight of a condensate of as many atoms as the Thomas-Fermi cloud with chemical potential
`μ`: it starts from a state of lowest energy in the trap `T` and follows the Gross-Pitaevskii equation
without a trap. That there is such a `ψ` is not proved here. -/
structure IsRelease (T : HarmonicTrap 3) (g μ : ℝ) (ψ : ℝ → (Fin 3 → ℝ) → ℂ) : Prop where
  wave : IsWave T (∫ x, density T g μ x) (ψ 0)
  lowest : IsMinimiser T.m g (potential T) (ψ 0)
  flight : IsGPSolution T.m g (fun _ => 0) ψ

/-- The relative error `(2 + √5 L)² (𝓔/𝓔_TF - 1)` of the mean squares, with `𝓔` the lowest
Gross-Pitaevskii energy. -/
noncomputable def releaseError (T : HarmonicTrap 3) (g μ L : ℝ) : ℝ :=
  (2 + √5 * L) ^ 2 * (gpGround T g (∫ x, density T g μ x) / energy T g (density T g μ) - 1)

theorem releaseError_nonneg (hg : 0 < g) (hμ : 0 < μ) (L : ℝ) : 0 ≤ releaseError T g μ L := by
  have h1 := (one_le_div (ThomasFermi.energy_density_pos hg hμ)).2 (ThomasFermi.gpGround_ge (T := T) hg hμ)
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 h1)

theorem releaseError_mono (hg : 0 < g) (hμ : 0 < μ) {L L' : ℝ} (h0 : 0 ≤ L) (h : L ≤ L') :
    releaseError T g μ L ≤ releaseError T g μ L' := by
  have h1 := (one_le_div (ThomasFermi.energy_density_pos hg hμ)).2 (ThomasFermi.gpGround_ge (T := T) hg hμ)
  have h5 := Real.sqrt_nonneg 5
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sub_nonneg.2 h1)
  have := mul_le_mul_of_nonneg_left h h5
  linarith

section Ground

variable (hg : 0 < g) (hμ : 0 < μ) (h : IsScaling T.ω b v) (hψ : IsRelease T g μ ψ)
  {i₀ j₀ : Fin 3} (hi : ∀ j, T.ω j ≤ T.ω i₀) (hj : ∀ j, T.ω j₀ ≤ T.ω j)

include hg hμ h hψ hi hj in
/-- **The size of the released condensate, quantum pressure included.** At every time `t ≥ 0` and along
every axis the mean square of the position is that of the scaling solution, up to the fraction
`(2 + √5 L)² (𝓔/𝓔_TF - 1)` with `L = √6 (ω_max/ω_min) arctan((ω_min/ω_max) √(b_W - 1))`. -/
theorem meanSquare_released {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    |(∫ x, x i ^ 2 * ‖ψ t x‖ ^ 2) / (∫ x, x i ^ 2 * expandingDensity T g μ b x t) - 1| ≤
      releaseError T g μ (expansionLength (T.ω j₀ / T.ω i₀) (fun t => b t i₀) t) := by
  have hm := T.hm
  have hw := T.hω i
  have hb := h.pos t i
  have hM := moments hg hμ h hψ.flight hψ.wave
  have hC := h.comparison T.hω hi hj
  have hbal : Moments.InBalance T.ω T.m (fun t => meanSquare (ψ t)) (fun t => outflow T.m (ψ t))
      (fun t => axisKinetic T.m (ψ t)) (fun t => interaction g (ψ t)) :=
    ⟨fun i => ThomasFermi.axis_rest hψ.wave hψ.lowest i,
      fun i => ThomasFermi.axis_virial hψ.wave hψ.lowest i⟩
  have hL := expansionLength_nonneg (div_pos (T.hω j₀) (T.hω i₀)) (fun t => b t i₀) t
  have h1 := hM.deviation_le h T.hω hm hC hbal ht hL i
  rw [excess_zero hg hμ h hψ.wave, ThomasFermi.gpEnergy_of_minimiser hψ.wave hψ.lowest] at h1
  have hN := ThomasFermi.number_pos (T := T) hg hμ
  have hE := ThomasFermi.energy_density T hg hμ
  have hax := axis_energy (T := T) hg hμ i
  have hX := meanSquare_thomasFermi (T := T) hg hμ i
  rw [meanSquare_expanding h, releaseError, hE]
  rw [hE, deviation] at h1
  change |T.m / 2 * T.ω i ^ 2 * (∫ x, x i ^ 2 * ‖ψ t x‖ ^ 2) / b t i ^ 2 - _| ≤ _ at h1
  set N := ∫ x, density T g μ x
  set X := ∫ x, x i ^ 2 * density T g μ x
  set Y := ∫ x : Fin 3 → ℝ, x i ^ 2 * ‖ψ t x‖ ^ 2
  have hu : 0 < μ / 7 * N := by positivity
  have e1 : Y / (b t i ^ 2 * X) - 1 =
      (T.m / 2 * T.ω i ^ 2 * Y / b t i ^ 2 - μ / 7 * N) / (μ / 7 * N) := by
    rw [← hax]; field_simp
  rw [e1, abs_div, abs_of_pos hu, div_le_iff₀ hu]
  refine h1.trans (le_of_eq ?_)
  field_simp

include hg hμ h hψ hi hj in
/-- **One bound for all times**, with `L = √6 (π/2) ω_max/ω_min`. -/
theorem meanSquare_released_uniform {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    |(∫ x, x i ^ 2 * ‖ψ t x‖ ^ 2) / (∫ x, x i ^ 2 * expandingDensity T g μ b x t) - 1| ≤
      releaseError T g μ (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2)) := by
  have hκ := div_pos (T.hω j₀) (T.hω i₀)
  exact (meanSquare_released hg hμ h hψ hi hj ht i).trans
    (releaseError_mono hg hμ (expansionLength_nonneg hκ _ t) (expansionLength_le hκ _ t))

include hg hμ h hψ hi hj in
/-- **One bound for all traps**, with `L = √6 √(b_W - 1)`, for flights that are not too long. -/
theorem meanSquare_released_early {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    |(∫ x, x i ^ 2 * ‖ψ t x‖ ^ 2) / (∫ x, x i ^ 2 * expandingDensity T g μ b x t) - 1| ≤
      releaseError T g μ (√6 * √(b t i₀ - 1)) := by
  have hκ := div_pos (T.hω j₀) (T.hω i₀)
  exact (meanSquare_released hg hμ h hψ hi hj ht i).trans
    (releaseError_mono hg hμ (expansionLength_nonneg hκ _ t) (expansionLength_le_sqrt hκ _ t))

/-- The scaling solution has the mean squares `(2μ/7m) (bᵢ/ωᵢ)²` per atom. -/
theorem ratio_expanding (hg : 0 < g) (hμ : 0 < μ) (h : IsScaling T.ω b v) (t : ℝ) (i j : Fin 3) :
    (∫ x : Fin 3 → ℝ, x i ^ 2 * expandingDensity T g μ b x t) /
      (∫ x : Fin 3 → ℝ, x j ^ 2 * expandingDensity T g μ b x t) =
        ((b t i / T.ω i) / (b t j / T.ω j)) ^ 2 := by
  have hm := T.hm.ne'
  have hw := fun k => (T.hω k).ne'
  have hb := fun k => (h.pos t k).ne'
  have hN := (ThomasFermi.number_pos (T := T) hg hμ).ne'
  have e : ∀ k, ∫ x, x k ^ 2 * density T g μ x = 2 * μ / (7 * T.m) * (∫ x, density T g μ x) /
      T.ω k ^ 2 := fun k => by
    have h1 := axis_energy (T := T) hg hμ k
    have := hw k
    field_simp at h1 ⊢
    linarith
  rw [meanSquare_expanding h, meanSquare_expanding h, e, e]
  have h1 := hw i
  have h2 := hw j
  have h3 := hb i
  have h4 := hb j
  have h5 := hμ.ne'
  field_simp

/-- Two quotients near one, and the quotient of what they are quotients of. -/
private theorem ratio_bound {A B a c e : ℝ} (ha : 0 < a) (hc : 0 < c) (he : e < 1)
    (h1 : |A / a - 1| ≤ e) (h2 : |B / c - 1| ≤ e) :
    0 < B ∧ (1 - e) / (1 + e) * (a / c) ≤ A / B ∧ A / B ≤ (1 + e) / (1 - e) * (a / c) := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans h1
  have h1e : 0 < 1 - e := by linarith
  rw [abs_le] at h1 h2
  have a1 : (1 - e) * a ≤ A := by rw [← le_div_iff₀ ha]; linarith
  have a2 : A ≤ (1 + e) * a := by rw [← div_le_iff₀ ha]; linarith
  have b1 : (1 - e) * c ≤ B := by rw [← le_div_iff₀ hc]; linarith
  have b2 : B ≤ (1 + e) * c := by rw [← div_le_iff₀ hc]; linarith
  have hA : 0 < A := (mul_pos h1e ha).trans_le a1
  have hB : 0 < B := (mul_pos h1e hc).trans_le b1
  refine ⟨hB, ?_, ?_⟩
  · rw [div_mul_div_comm]
    exact div_le_div₀ hA.le a1 hB b2
  · rw [div_mul_div_comm]
    exact div_le_div₀ (by positivity) a2 (mul_pos h1e hc) b1

include hg hμ h hψ hi hj in
/-- **The aspect ratio, quantum pressure included.** While the error `e` is below one, the ratio of the
mean squares along two axes is that of the scaling solution, `((bᵢ/ωᵢ)/(bⱼ/ωⱼ))²`, up to a factor
between `(1 - e)/(1 + e)` and `(1 + e)/(1 - e)`. -/
theorem aspectRatio_released {t : ℝ} (ht : 0 ≤ t) (i j : Fin 3)
    (he : releaseError T g μ (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2)) < 1) :
    let e := releaseError T g μ (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2))
    let R := ((b t i / T.ω i) / (b t j / T.ω j)) ^ 2
    (1 - e) / (1 + e) * R ≤ (∫ x, x i ^ 2 * ‖ψ t x‖ ^ 2) / (∫ x, x j ^ 2 * ‖ψ t x‖ ^ 2) ∧
      (∫ x, x i ^ 2 * ‖ψ t x‖ ^ 2) / (∫ x, x j ^ 2 * ‖ψ t x‖ ^ 2) ≤ (1 + e) / (1 - e) * R := by
  intro e R
  have hpos : ∀ k, 0 < ∫ x : Fin 3 → ℝ, x k ^ 2 * expandingDensity T g μ b x t := fun k => by
    rw [meanSquare_expanding h]
    exact mul_pos (pow_pos (h.pos t k) 2) (meanSquare_thomasFermi hg hμ k)
  have key := (ratio_bound (hpos i) (hpos j) he
    (meanSquare_released_uniform hg hμ h hψ hi hj ht i)
    (meanSquare_released_uniform hg hμ h hψ hi hj ht j)).2
  rwa [ratio_expanding hg hμ h] at key

end Ground

/-! ## E. Many atoms -/

section Limit

open ThomasFermi (coupling chemPot oscLength coupling_pos chemPot_pos)

variable (T) in
/-- The error for `N` atoms with scattering length `a`, over all times and axes. -/
noncomputable def releaseErrorOf (i₀ j₀ : Fin 3) (a N : ℝ) : ℝ :=
  releaseError T (coupling T a) (chemPot T a N) (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2))

/-- **The error vanishes for many atoms**, `N a/a_ho → ∞` in a fixed trap. -/
theorem tendsto_releaseError {ι : Type*} {l : Filter ι} {N a : ι → ℝ} (hN : ∀ i, 0 < N i)
    (ha : ∀ i, 0 < a i) (hl : Tendsto (fun i => N i * a i / oscLength T) l atTop) (i₀ j₀ : Fin 3) :
    Tendsto (fun i => releaseErrorOf T i₀ j₀ (a i) (N i)) l (𝓝 0) := by
  have h1 := ((ThomasFermi.tendsto_energy_ratio (T := T) hN ha hl).sub_const 1).const_mul
    ((2 + √5 * (√6 / (T.ω j₀ / T.ω i₀) * (Real.pi / 2))) ^ 2)
  rw [sub_self, mul_zero] at h1
  refine h1.congr fun i => ?_
  rw [releaseErrorOf, releaseError, ThomasFermi.integral_density_chemPot (ha i) (hN i)]

/-- **The scaling solution becomes exact for the size of the cloud, uniformly in time.** Take
condensates with `N a/a_ho → ∞` in a fixed trap, and any `ε > 0`. From some point on, every release has
at all times and along all axes a mean square within the fraction `ε` of the scaling solution. -/
theorem tendsto_meanSquare (h : IsScaling T.ω b v) {ι : Type*} {l : Filter ι} {N a : ι → ℝ}
    (hN : ∀ i, 0 < N i) (ha : ∀ i, 0 < a i)
    (hl : Tendsto (fun i => N i * a i / oscLength T) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ ψ, IsRelease T (coupling T (a n)) (chemPot T (a n) (N n)) ψ → ∀ t, 0 ≤ t → ∀ i,
      |(∫ x, x i ^ 2 * ‖ψ t x‖ ^ 2) / (∫ x, x i ^ 2 *
        expandingDensity T (coupling T (a n)) (chemPot T (a n) (N n)) b x t) - 1| < ε := by
  obtain ⟨i₀, hi⟩ := Finite.exists_max T.ω
  obtain ⟨j₀, hj⟩ := Finite.exists_min T.ω
  filter_upwards [(tendsto_releaseError hN ha hl i₀ j₀).eventually_lt_const hε] with n hn ψ hψ t ht i
  exact (meanSquare_released_uniform (coupling_pos (ha n)) (chemPot_pos (ha n) (hN n)) h hψ hi hj
    ht i).trans_lt hn

/-- **The aspect ratio inverts, quantum pressure included.** Let the trap be tighter along `i` than along
`j`. There are times `s < t₂` such that for `N a/a_ho` large enough every released condensate is shorter
along `i` until `s` and longer along `i` at all times after `t₂`, measured by the mean square. The times
depend only on the trap. -/
theorem aspectRatio_inverts (h : IsScaling T.ω b v) {ι : Type*} {l : Filter ι} {N a : ι → ℝ}
    (hN : ∀ i, 0 < N i) (ha : ∀ i, 0 < a i)
    (hl : Tendsto (fun i => N i * a i / oscLength T) l atTop) {i j : Fin 3} (hij : T.ω j < T.ω i) :
    ∃ s t₂, 0 < s ∧ s < t₂ ∧
      ∀ᶠ n in l, ∀ ψ, IsRelease T (coupling T (a n)) (chemPot T (a n) (N n)) ψ →
        (∀ t ∈ Set.Icc 0 s, ∫ x, x i ^ 2 * ‖ψ t x‖ ^ 2 < ∫ x, x j ^ 2 * ‖ψ t x‖ ^ 2) ∧
          ∀ t, t₂ ≤ t → ∫ x, x j ^ 2 * ‖ψ t x‖ ^ 2 < ∫ x, x i ^ 2 * ‖ψ t x‖ ^ 2 := by
  obtain ⟨i₀, hi⟩ := Finite.exists_max T.ω
  obtain ⟨j₀, hj⟩ := Finite.exists_min T.ω
  have hwi := T.hω i
  have hwj := T.hω j
  set ρ : ℝ → ℝ := fun t => (b t i / T.ω i) / (b t j / T.ω j) with hρ
  have hρ0 : ∀ t, 0 < ρ t := fun t => div_pos (div_pos (h.pos t i) hwi) (div_pos (h.pos t j) hwj)
  -- the scaling solution is well below one at first and well above one in the end
  obtain ⟨r, hr, hlim⟩ := h.limit_ratio T.hω hij
  have hr1 : 1 < (1 + r) / 2 := by linarith
  obtain ⟨t₂', ht₂'⟩ := (hlim.eventually_const_lt (show (1 + r) / 2 < r by linarith)).exists_forall_of_atTop
  have h0 : ρ 0 = T.ω j / T.ω i := by simp only [hρ, h.one]; field_simp
  have hq : T.ω j / T.ω i < 1 := (div_lt_one hwi).2 hij
  obtain ⟨q, hq1, hq2⟩ := exists_between hq
  have hρc : Continuous ρ := ((h.continuous_stretch i).div_const _).div
    ((h.continuous_stretch j).div_const _) fun t => (div_pos (h.pos t j) hwj).ne'
  obtain ⟨s, hs, hsq⟩ : ∃ s, 0 < s ∧ ∀ t ∈ Set.Icc 0 s, ρ t < q := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ρ t < q := hρc.continuousAt.eventually_lt_const (by rw [h0]; exact hq1)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨δ / 2, half_pos hδ, fun t ht => hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hq0 : 0 < q := (div_pos hwj hwi).trans hq1
  -- an error that is small enough for both
  have p1 : Tendsto (fun e : ℝ => 1 + e) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_add 1
  have p2 : Tendsto (fun e : ℝ => 1 - e) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_sub 1
  have hc : Tendsto (fun e : ℝ => (1 + e) / (1 - e)) (𝓝 0) (𝓝 1) := by
    have := p1.div p2 one_ne_zero
    rw [div_one] at this
    exact this
  have hc' : Tendsto (fun e : ℝ => (1 - e) / (1 + e)) (𝓝 0) (𝓝 1) := by
    have := p2.div p1 one_ne_zero
    rw [div_one] at this
    exact this
  have hq3 : 1 < (q ^ 2)⁻¹ := (one_lt_inv₀ (by positivity)).2 (by nlinarith)
  have hr3 : (((1 + r) / 2) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hE := tendsto_releaseError hN ha hl i₀ j₀
  refine ⟨s, max t₂' (s + 1), hs, (lt_add_one s).trans_le (le_max_right _ _), ?_⟩
  filter_upwards [hE.eventually_lt_const one_pos, (hc.comp hE).eventually_lt_const hq3,
    (hc'.comp hE).eventually_const_lt hr3] with n h1 h2 h3 ψ hψ
  simp only [Function.comp] at h2 h3
  have hg := coupling_pos (T := T) (ha n)
  have hμ := chemPot_pos (T := T) (ha n) (hN n)
  have h0e : 0 ≤ releaseErrorOf T i₀ j₀ (a n) (N n) := releaseError_nonneg hg hμ _
  have hpos : ∀ t, 0 ≤ t → ∀ k, 0 < ∫ x : Fin 3 → ℝ, x k ^ 2 * ‖ψ t x‖ ^ 2 := fun t ht k => by
    have hp : 0 < ∫ x : Fin 3 → ℝ, x k ^ 2 *
        expandingDensity T (coupling T (a n)) (chemPot T (a n) (N n)) b x t := by
      rw [meanSquare_expanding h]
      exact mul_pos (pow_pos (h.pos t k) 2) (meanSquare_thomasFermi hg hμ k)
    have hk := meanSquare_released_uniform hg hμ h hψ hi hj ht k
    exact (ratio_bound hp hp h1 hk hk).1
  constructor
  · intro t ht
    have hk := (aspectRatio_released hg hμ h hψ hi hj ht.1 i j h1).2
    have hp := hpos t ht.1 j
    rw [← div_lt_one hp]
    refine hk.trans_lt ?_
    have h4 : ρ t ^ 2 < q ^ 2 := pow_lt_pow_left₀ (hsq t ht) (hρ0 t).le two_ne_zero
    calc _ < (q ^ 2)⁻¹ * q ^ 2 := mul_lt_mul'' h2 h4 (div_nonneg
            (add_nonneg zero_le_one h0e) (sub_pos.2 h1).le) (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  · intro t ht
    have ht0 : 0 ≤ t := by linarith [(le_max_right t₂' (s + 1)).trans ht]
    have hk := (aspectRatio_released hg hμ h hψ hi hj ht0 i j h1).1
    have hp := hpos t ht0 j
    rw [← one_lt_div hp]
    refine lt_of_lt_of_le ?_ hk
    have h4 : ((1 + r) / 2) ^ 2 < ρ t ^ 2 :=
      pow_lt_pow_left₀ (ht₂' t ((le_max_left _ _).trans ht)) (by linarith) two_ne_zero
    calc (1 : ℝ) = (((1 + r) / 2) ^ 2)⁻¹ * ((1 + r) / 2) ^ 2 := (inv_mul_cancel₀ (by positivity)).symm
      _ < _ := mul_lt_mul'' h3 h4 (by positivity) (sq_nonneg _)

end Limit

end PhyslibColdAtoms.TimeOfFlight
