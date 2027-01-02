/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import PhyslibColdAtoms.Correlations.TrappedGas

/-!
# Hanbury Brown and Twiss correlations with finite detector bins

## Overview

Each detector samples finitely many positions. Its response at a point can include
a quadrature weight and an efficiency. Sum the coincidence counts over both bins
and divide by the product of the summed singles. A bright part of a bin then carries
more weight than a faint part, even if the efficiencies are equal.

## Key results

* `measured_eq_average` gives the weight of each pair of positions in the measured
  correlation. `sum_share` and `share_nonneg` show that the weights form a probability
  distribution in each bin.
* `measured_scale` shows that a uniform efficiency change in either arm cancels.
* `tendsto_bins_bose` and `tendsto_bins_fermi` take the limit of the summed thermal
  counts of the released gas. Each local value is one plus or minus the coherence.
* `point_response` recovers a pair of point detectors.

## Hypotheses

The two detector responses multiply. We count ordered pairs of distinct atoms,
using normal ordering also when the bins overlap. There is no added background,
dead time or saturation. A physical normalisation needs positive total singles in
both bins. The released gas is ideal, in thermal equilibrium in a harmonic trap
with positive temperature and fugacity between zero and one. Both atoms are
observed at the same time. The number of sample positions stays finite while
the field includes more and more trap levels.
-/

namespace PhyslibColdAtoms.Correlations.DetectorBins

open Filter Topology Finset
open PhyslibColdAtoms.TimeOfFlight PhyslibQuantumMechanics
open PhyslibQuantumMechanics.ManyParticles

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ## Counts and weights -/

/-- A nonnegative detector response with at least one active point. -/
def Active (a : ι → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ ∃ i, 0 < a i

/-- Mean count in a bin with response `a` and local density `ρ`. -/
def singles (a ρ : ι → ℝ) : ℝ := ∑ i, a i * ρ i

/-- Mean coincidence count for two independent detector responses. -/
def pairs (a : ι → ℝ) (b : κ → ℝ) (C : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * b j * C i j

/-- Measured second-order correlation. The denominator is the count expected
for independent atoms. -/
def measured (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ) (C : ι → κ → ℝ) : ℝ :=
  pairs a b C / (singles a ρ * singles b σ)

/-- Fraction of the singles in the bin coming from sample point `i`. -/
def share (a ρ : ι → ℝ) (i : ι) : ℝ := a i * ρ i / singles a ρ

/-- Average of the local correlations, with one singles weight for each arm. -/
def average (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ) (g : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, share a ρ i * share b σ j * g i j

/-- An active bin has positive singles when the density is positive throughout. -/
theorem singles_pos {a ρ : ι → ℝ} (ha : Active a) (hρ : ∀ i, 0 < ρ i) :
    0 < singles a ρ := by
  obtain ⟨i, hi⟩ := ha.2
  exact sum_pos' (fun j _ => mul_nonneg (ha.1 j) (hρ j).le)
    ⟨i, mem_univ i, mul_pos hi (hρ i)⟩

/-- Nonnegative density and response give each sample a nonnegative weight. -/
theorem share_nonneg {a ρ : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hρ : ∀ i, 0 ≤ ρ i) (i : ι) :
    0 ≤ share a ρ i :=
  div_nonneg (mul_nonneg (ha i) (hρ i)) (sum_nonneg fun j _ => mul_nonneg (ha j) (hρ j))

/-- The fractions of the single counts sum to one. -/
theorem sum_share {a ρ : ι → ℝ} (h : 0 < singles a ρ) : ∑ i, share a ρ i = 1 := by
  simp only [share, ← sum_div]
  exact div_self h.ne'

/-- If the mean pair density is `ρ σ g`, the measured correlation is the
singles-weighted average of `g`. The identity allows dark points with zero pair
density. The weights are normalised whenever the summed singles are positive. -/
theorem measured_eq_average (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ)
    (C g : ι → κ → ℝ) (h : ∀ i j, C i j = ρ i * σ j * g i j) :
    measured a b ρ σ C = average a b ρ σ g := by
  simp only [measured, pairs, sum_div, average, share]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h, div_mul_div_comm, div_mul_eq_mul_div]
  congr 1
  ring

/-- For positive local densities the local correlations are recovered by
dividing the pair density by the product of the two densities. -/
theorem measured_eq_local (a : ι → ℝ) (b : κ → ℝ) {ρ : ι → ℝ} {σ : κ → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hσ : ∀ j, 0 < σ j) (C : ι → κ → ℝ) :
    measured a b ρ σ C = average a b ρ σ (fun i j => C i j / (ρ i * σ j)) :=
  measured_eq_average _ _ _ _ _ _ fun i j =>
    (mul_div_cancel₀ _ (mul_pos (hρ i) (hσ j)).ne').symm

/-- Uniform efficiency factors in the two arms cancel independently. -/
theorem measured_scale (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ) (C : ι → κ → ℝ)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    measured (fun i => u * a i) (fun j => v * b j) ρ σ C = measured a b ρ σ C := by
  have hp : pairs (fun i => u * a i) (fun j => v * b j) C = (u * v) * pairs a b C := by
    simp only [pairs, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [measured, hp, measured]
  simp only [singles, mul_assoc, ← mul_sum]
  rw [mul_div_mul_left _ _ hu.ne', mul_left_comm _ v _, mul_div_mul_left _ _ hv.ne']

/-- If all local correlations lie in an interval, so does the bin average. -/
theorem average_bounds {a ρ : ι → ℝ} {b σ : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ j, 0 ≤ σ j)
    (hx : 0 < singles a ρ) (hy : 0 < singles b σ) {g : ι → κ → ℝ} {l u : ℝ}
    (hg : ∀ i j, g i j ∈ Set.Icc l u) : average a b ρ σ g ∈ Set.Icc l u := by
  have aux (v : ℝ) : average a b ρ σ (fun _ _ => v) = v := by
    simp only [average, ← sum_mul, ← mul_sum, sum_share hx, sum_share hy, mul_one, one_mul]
  have mono {f g : ι → κ → ℝ} (h : ∀ i j, f i j ≤ g i j) :
      average a b ρ σ f ≤ average a b ρ σ g :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j)
      (mul_nonneg (share_nonneg ha hρ i) (share_nonneg hb hσ j))
  exact ⟨(aux l).symm.le.trans (mono fun i j => (hg i j).1),
    (mono fun i j => (hg i j).2).trans (aux u).le⟩

/-- A single sample in each arm recovers the local correlation, with arbitrary
positive detector efficiencies and densities. -/
theorem point_response {a b ρ σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hρ : 0 < ρ) (hσ : 0 < σ) (g : ℝ) :
    measured (fun _ : Unit => a) (fun _ : Unit => b) (fun _ => ρ) (fun _ => σ)
      (fun _ _ => ρ * σ * g) = g := by
  simp only [measured, pairs, singles, Fintype.sum_unique]
  field_simp

/-! ## Limits of local counts -/

/-- If the local densities have positive limits, the measured correlation tends
to the weighted mean of the local limits. There is no positivity requirement
on each finite approximation. A sample may initially receive no particles. -/
theorem tendsto_measured {α : Type*} {l : Filter α} {a ρ : ι → ℝ} {b σ : κ → ℝ}
    {g : ι → κ → ℝ} {u : α → ι → ℂ} {v : α → κ → ℂ} {C : α → ι → κ → ℂ}
    (ha : Active a) (hb : Active b) (hρ : ∀ i, 0 < ρ i) (hσ : ∀ j, 0 < σ j)
    (hu : ∀ i, Tendsto (fun s => u s i) l (𝓝 (ρ i : ℂ)))
    (hv : ∀ j, Tendsto (fun s => v s j) l (𝓝 (σ j : ℂ)))
    (hg : ∀ i j, Tendsto (fun s => C s i j / (u s i * v s j)) l (𝓝 (g i j : ℂ))) :
    Tendsto (fun s => measured a b (fun i => (u s i).re) (fun j => (v s j).re)
      (fun i j => (C s i j).re)) l (𝓝 (average a b ρ σ g)) := by
  have hC (i : ι) (j : κ) : Tendsto (fun s => (C s i j).re) l (𝓝 (ρ i * σ j * g i j)) := by
    have hd := (hu i).mul (hv j)
    have hn : (ρ i : ℂ) * (σ j : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (hρ i) (hσ j)).ne'
    have ht : Tendsto (fun s => C s i j) l (𝓝 (↑(ρ i * σ j * g i j) : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul]
      refine (hd.mul (hg i j)).congr' ?_
      filter_upwards [hd.eventually_ne hn] with s hs
      exact mul_div_cancel₀ _ hs
    exact Complex.continuous_re.continuousAt.tendsto.comp ht
  have hx : Tendsto (fun s => singles a (fun i => (u s i).re)) l (𝓝 (singles a ρ)) := by
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    exact Complex.continuous_re.continuousAt.tendsto.comp (hu i)
  have hy : Tendsto (fun s => singles b (fun j => (v s j).re)) l (𝓝 (singles b σ)) := by
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    exact Complex.continuous_re.continuousAt.tendsto.comp (hv j)
  rw [← measured_eq_average a b ρ σ (fun i j => ρ i * σ j * g i j) g (fun _ _ => rfl)]
  refine Tendsto.div ?_ (hx.mul hy) (mul_pos (singles_pos ha hρ) (singles_pos hb hσ)).ne'
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hC i j).const_mul _

section Thermal

/-! ## Thermal counts after release -/

variable {B F K X : Type*} [DecidableEq B] [LinearOrder F]
  {x : B → ℝ} {y : F → ℝ}

/-- Normal-ordered coincidences and singles of a field in the thermal state.
The responses act on the counts before normalisation. -/
def thermalBins (a : ι → ℝ) (b : κ → ℝ) (p : ι → X) (q : κ → X) (x : B → ℝ) (y : F → ℝ)
    (ψd ψ : X → Module.End ℂ (Fock B F)) : ℝ :=
  measured a b (fun i => (Fock.thermalMean x y (ψd (p i) * ψ (p i))).re)
    (fun j => (Fock.thermalMean x y (ψd (q j) * ψ (q j))).re)
    (fun i j => (Fock.thermalMean x y (ψd (p i) * ψd (q j) * ψ (q j) * ψ (p i))).re)

private theorem single_field [DecidableEq K] {ε : ℝ} {w : K → ℝ}
    {a ad : K → Fock.ladderAlgebra B F} (h : Fock.IsBoltzmann x y)
    (ht : IsThermal (ε : ℂ) a ad (fun k => (w k : ℂ)) (Fock.thermal h))
    (S : Finset K) (u : K → X → ℂ) (r : X) :
    Fock.thermalMean x y
      (fieldDag S u (fun k => (ad k : Module.End ℂ (Fock B F))) r *
       field S u (fun k => (a k : Module.End ℂ (Fock B F))) r) =
      (modeDens S (IsThermal.occ ε w) u r : ℂ) := by
  have e := ht.corr1_field (S := S) (u := u) r r
  rw [modeCorr_self, corr1, Fock.thermal_apply, Subalgebra.coe_mul] at e
  change Fock.thermalMean x y
    ((Fock.ladderAlgebra B F).val (fieldDag S u ad r) *
     (Fock.ladderAlgebra B F).val (field S u a r)) = _ at e
  simp only [fieldDag, field, map_sum, map_smul] at e
  exact e

variable {d : ℕ} {T : HarmonicTrap d} {kT z t ε : ℝ}

/-- Local density after release, with the volume factor from free expansion. -/
def flightDensity (T : HarmonicTrap d) (kT z t ε : ℝ) (r : Fin d → ℝ) : ℝ :=
  (∏ i, growth (T.ω i) t)⁻¹ * cloudSum (trapLength T) (quantumFactor T kT) ε z
    (shrink T t r) (shrink T t r)

/-- Exchange term at the two positions after the flight. -/
def exchange (T : HarmonicTrap d) (kT z t ε : ℝ) (r s : Fin d → ℝ) : ℝ :=
  coherence (trapLength T) (quantumFactor T kT) ε z (shrink T t r) (shrink T t s)

private theorem flight_limit [DecidableEq K] (e : K ≃ (Fin d → ℕ))
    {c cd : K → Fock.ladderAlgebra B F} (h : Fock.IsBoltzmann x y)
    (ht : IsThermal (ε : ℂ) c cd (fun k => (levelFactor T kT z (e k) : ℂ)) (Fock.thermal h))
    (hT : 0 < kT) (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1)
    (t : ℝ) (r : Fin d → ℝ) :
    Tendsto (fun S => Fock.thermalMean x y
      (fieldDag S (flightWave T t e) (fun k => (cd k : Module.End ℂ (Fock B F))) r *
       field S (flightWave T t e) (fun k => (c k : Module.End ℂ (Fock B F))) r)) atTop
      (𝓝 (flightDensity T kT z t ε r : ℂ)) := by
  simp only [single_field h ht]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hasSum_flight_density (T := T) t e hT hε hz hz1 r)

variable (e : K ≃ (Fin d → ℕ)) (t : ℝ) (p : ι → Fin d → ℝ) (q : κ → Fin d → ℝ)
  {a : ι → ℝ} {b : κ → ℝ}

/-- For bosons the count ratio tends to the average of `1 + |g⁽¹⁾|²` over
the bins. The weights contain the densities of the actual expanding cloud. -/
theorem tendsto_bins_bose [DecidableEq K] (hT : 0 < kT) (hz : 0 < z) (hz1 : z < 1)
    (ha : Active a) (hb : Active b) :
    Tendsto (fun S => thermalBins (F := Empty) a b p q
      (fun k => levelFactor T kT z (e k)) (fun _ => 0)
      (fieldDag S (flightWave T t e) Fock.raise) (field S (flightWave T t e) Fock.lower)) atTop
      (𝓝 (average a b (flightDensity T kT z t 1 ∘ p) (flightDensity T kT z t 1 ∘ q)
        (fun i j => 1 + exchange T kT z t 1 (p i) (q j)))) := by
  have h : Fock.IsBoltzmann (F := Empty) (fun k => levelFactor T kT z (e k)) (fun _ => 0) :=
    ⟨fun _ => levelFactor_nonneg hz _, fun _ => levelFactor_lt_one hT hz hz1 _,
      summable_levelFactor e hT, fun _ => le_rfl, summable_zero⟩
  have hd := flight_density_pos (T := T) t hT (Or.inl rfl) hz hz1
  have lim := flight_limit (T := T) (c := Fock.lowerA) (cd := Fock.raiseA) e h
    (by simpa using Fock.isThermal_bose h) hT (Or.inl rfl) hz hz1 t
  exact tendsto_measured ha hb (fun i => hd (p i)) (fun j => hd (q j))
    (fun i => lim (p i)) (fun j => lim (q j))
    (fun i j => tendsto_g2_released_bose t e hT hz hz1 (p i) (q j))

/-- For fermions the count ratio tends to the average of `1 - |g⁽¹⁾|²`.
The two bins may overlap or even coincide. -/
theorem tendsto_bins_fermi [LinearOrder K] (hT : 0 < kT) (hz : 0 < z) (hz1 : z < 1)
    (ha : Active a) (hb : Active b) :
    Tendsto (fun S => thermalBins (B := Empty) a b p q
      (fun _ => 0) (fun k => levelFactor T kT z (e k))
      (fieldDag S (flightWave T t e) Fock.fill) (field S (flightWave T t e) Fock.empty)) atTop
      (𝓝 (average a b (flightDensity T kT z t (-1) ∘ p) (flightDensity T kT z t (-1) ∘ q)
        (fun i j => 1 - exchange T kT z t (-1) (p i) (q j)))) := by
  have h : Fock.IsBoltzmann (B := Empty) (fun _ => 0) (fun k => levelFactor T kT z (e k)) :=
    ⟨fun _ => le_rfl, fun _ => one_pos, summable_zero,
      fun _ => levelFactor_nonneg hz _, summable_levelFactor e hT⟩
  have hd := flight_density_pos (T := T) t hT (Or.inr rfl) hz hz1
  have lim := flight_limit (T := T) (c := Fock.emptyA) (cd := Fock.fillA) e h
    (by simpa using Fock.isThermal_fermi h) hT (Or.inr rfl) hz hz1 t
  exact tendsto_measured ha hb (fun i => hd (p i)) (fun j => hd (q j))
    (fun i => lim (p i)) (fun j => lim (q j))
    (fun i j => tendsto_g2_released_fermi t e hT hz hz1 (p i) (q j))

end Thermal

end

end PhyslibColdAtoms.Correlations.DetectorBins
