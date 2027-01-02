/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingSurvival
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingRates

/-!
# Recoil transport with a dark level

## Overview

The classical label stores a Doppler shift u. The coherent drive
uses detuning Δ − u. Each bright or dark branch of spontaneous
decay and each incoherent return has its own law of momentum transfer.
A missed bright emission still moves the atom. A background count
removes a trajectory from the quiet record without moving the atom.

## Key results

* `sum_quiet` cancels the redistribution of each of the three jumps
  separately, keeping the drive at the detuning of the source label.
* `flow_positive` gives positivity of every momentum block after a quiet
  interval, including a free interval with both detection rates zero.

## Hypotheses

The classical labels form a finite set with no coherence between labels.
All three transition tables are stochastic. The detector registers a
fraction η of the bright emissions and no dark emissions or returns.
The no-record interpretation uses 0 ≤ η ≤ 1 and nonnegative background
rate b. The classical routing table may include a momentum cutoff.
-/

namespace PhyslibColdAtoms.Doppler.ShelvingMotion

open Matrix NormedSpace PhyslibQuantumMechanics.Lindblad
  PhyslibQuantumMechanics.AtomicPhysics.Shelving
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

/-- Channel 0 is bright emission, 1 is shelving and 2 is return.
Each row starts at the current momentum and selects the next one. -/
structure Model (σ : Type) [Fintype σ] where
  shift : σ → ℝ
  step : Fin 3 → σ → σ → ℝ
  pos : ∀ c i j, 0 ≤ step c i j
  row : ∀ c i, ∑ j, step c i j = 1

variable {σ : Type} [Fintype σ]
local notation "E" => σ → Mat
local notation "Op" => (σ → Mat) →L[ℂ] (σ → Mat)

private def keep (η : ℝ) (c : Fin 3) : ℝ := if c = 0 then 1 - η else 1

private def driftAt (P : Model σ) (Γ Δ Ω β κ b : ℝ) (i : σ) : Mat :=
  drift (drive (Δ - P.shift i) Ω) (jumps Γ β κ) - ((b:ℂ)/2) • (1 : Mat)

private def gain (P : Model σ) (Γ β κ η : ℝ) (x : E) (j : σ) : Mat :=
  ∑ i, ∑ c, (P.step c i j : ℂ) • ((keep η c : ℂ) •
    (jumps Γ β κ c * x i * (jumps Γ β κ c)ᴴ))

/-- Momentum-resolved generator conditional on zero observed counts.
At η = b = 0 it describes all trajectories. -/
def quiet (P : Model σ) (Γ Δ Ω β κ η b : ℝ) : Op :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x i => driftAt P Γ Δ Ω β κ b i * x i +
      x i * (driftAt P Γ Δ Ω β κ b i)ᴴ + gain P Γ β κ η x i
    map_add' := by
      intro x y
      ext1 i
      simp only [Pi.add_apply, gain, Matrix.mul_add, Matrix.add_mul, smul_add,
        Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro z x
      ext1 i
      simp only [gain, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add,
        RingHom.id_apply, Finset.smul_sum]
      refine congrArg (fun t : Mat => (_ : Mat) + t) ?_
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_comm z, smul_comm z] }

/-- Evolution of the subnormalised ensemble with no registered events. -/
def flow (P : Model σ) (Γ Δ Ω β κ η b t : ℝ) : Op :=
  exp ((t : ℂ) • quiet P Γ Δ Ω β κ η b)

variable (P : Model σ) (Γ Δ Ω β κ η b : ℝ)

private theorem quiet_apply (x : E) (i : σ) :
    quiet P Γ Δ Ω β κ η b x i = driftAt P Γ Δ Ω β κ b i * x i +
      x i * (driftAt P Γ Δ Ω β κ b i)ᴴ + gain P Γ β κ η x i := rfl

private theorem sum_gain (x : E) :
    ∑ j, gain P Γ β κ η x j =
      ∑ i, ((∑ c, jumps Γ β κ c * x i * (jumps Γ β κ c)ᴴ) -
       (η:ℂ) • (jumps Γ β κ 0 * x i * (jumps Γ β κ 0)ᴴ)) := by
  unfold gain
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Complex.ofReal_sum, P.row, Complex.ofReal_one,
    one_smul, Fin.sum_univ_three]
  simp [keep, sub_smul]
  abel

/-- After summing over destinations the three gains return to their
source terms. Removal of detected bright jumps and the background are
the only changes from the sum of local Lindblad generators. -/
theorem sum_quiet (x : E) :
    ∑ i, quiet P Γ Δ Ω β κ η b x i =
    ∑ i, (generator (drive (Δ - P.shift i) Ω) (jumps Γ β κ) (x i) -
      (η:ℂ) • (jumps Γ β κ 0 * x i * (jumps Γ β κ 0)ᴴ) - (b:ℂ) • x i) := by
  simp only [quiet_apply]
  rw [Finset.sum_add_distrib, sum_gain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [generator_eq_drift (drive_hermitian _ _)]
  simp only [driftAt, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    star_div₀, star_ofNat, Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, one_mul, mul_one]
  rw [show (b:ℂ) • x i = ((b:ℂ)/2) • x i + ((b:ℂ)/2) • x i by
    rw [← add_smul, add_halves]]
  abel

private def positiveMaps (σ : Type) [Fintype σ] :
    Subsemiring ((σ → Mat) →L[ℂ] (σ → Mat)) where
  carrier := {T | ∀ x, (∀ i, (x i).PosSemidef) → ∀ i, (T x i).PosSemidef}
  zero_mem' := fun _ _ _ => PosSemidef.zero
  one_mem' := fun _ h => h
  add_mem' := fun h f x hx i => (h x hx i).add (f x hx i)
  mul_mem' := fun h f x hx => h _ (f x hx)

private theorem closed_positive :
    IsClosed (positiveMaps σ : Set (Op)) := by
  change IsClosed {T : Op | ∀ x : E, (∀ i, (x i).PosSemidef) → ∀ i, (T x i).PosSemidef}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun i => ?_
  exact isClosed_setOfPred_posSemidef.preimage
    (show Continuous (fun T : Op => T x i) by fun_prop)

private def correction (G : σ → Mat) : Op :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x i => G i * x i * (G i)ᴴ
    map_add' := by intros; ext1; simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intros; ext1; simp }

private theorem positive_gain {η : ℝ} (hη : η ≤ 1) (x : E)
    (hx : ∀ i, (x i).PosSemidef) (j : σ) :
    (gain P Γ β κ η x j).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => ?_
  have hw : 0 ≤ keep η c := by unfold keep; split <;> linarith
  exact Matrix.nonneg_iff_posSemidef.mpr ((((hx i).mul_mul_conjTranspose_same
    (jumps Γ β κ c)).smul (show (0:ℂ) ≤ keep η c from ⟨hw, rfl⟩)).smul
      (show (0:ℂ) ≤ P.step c i j from ⟨P.pos c i j, rfl⟩))

/-- Each time step is a blockwise congruence plus a positive mixture
of incoming jumps, up to a quadratic correction that vanishes in the limit. -/
theorem flow_positive {η t : ℝ} (hη : η ≤ 1) (ht : 0 ≤ t) {x : E}
    (hx : ∀ i, (x i).PosSemidef) :
    ∀ i, (flow P Γ Δ Ω β κ η b t x i).PosSemidef := by
  let G := driftAt P Γ Δ Ω β κ b
  have hr {r : ℝ} (h : 0 ≤ r) {T : Op} (hp : T ∈ positiveMaps σ) :
      (r:ℂ) • T ∈ positiveMaps σ :=
    fun y hy i => (hp y hy i).smul (show (0:ℂ) ≤ r from ⟨h, rfl⟩)
  suffices flow P Γ Δ Ω β κ η b t ∈ positiveMaps σ from this x hx
  refine exp_mem_of_step _ closed_positive hr _ (correction G) ?_ ht
  intro h hh y hy i
  have he : (1 + (h:ℂ) • (quiet P Γ Δ Ω β κ η b + (h:ℂ) • correction G)) y i =
      (1 + (h:ℂ) • G i) * y i * (1 + (h:ℂ) • G i)ᴴ + (h:ℂ) • gain P Γ β κ η y i := by
    have hk : correction G y i = G i * y i * (G i)ᴴ := rfl
    simp only [_root_.add_apply, _root_.smul_apply, one_apply_eq_self, Pi.add_apply,
      Pi.smul_apply, hk, quiet_apply, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_add]
    unfold G
    abel
  change ((1 + (h:ℂ) • (quiet P Γ Δ Ω β κ η b + (h:ℂ) • correction G)) y i).PosSemidef
  rw [he]
  exact ((hy i).mul_mul_conjTranspose_same _).add
    ((positive_gain P Γ β κ hη y hy i).smul (show (0:ℂ) ≤ h from ⟨hh.le, rfl⟩))

/-- The registered gain includes transferred bright population and background. -/
def click (P : Model σ) (Γ Δ Ω β κ η b : ℝ) : Op :=
  quiet P Γ Δ Ω β κ 0 0 - quiet P Γ Δ Ω β κ η b

/-- Splitting the no-count and registered parts does not change the
unconditional dynamics. -/
theorem generator_sum :
    quiet P Γ Δ Ω β κ η b + click P Γ Δ Ω β κ η b = quiet P Γ Δ Ω β κ 0 0 := by
  unfold click
  abel

/-- Both registered channels preserve positivity, including recoil of bright decays. -/
theorem click_positive {η b : ℝ} (hη : 0 ≤ η) (hb : 0 ≤ b)
    {x : E} (hx : ∀ i, (x i).PosSemidef) (i : σ) :
    (click P Γ Δ Ω β κ η b x i).PosSemidef := by
  have h : click P Γ Δ Ω β κ η b x i =
      (b:ℂ) • x i + (gain P Γ β κ 0 x i - gain P Γ β κ η x i) := by
    change quiet P Γ Δ Ω β κ 0 0 x i - quiet P Γ Δ Ω β κ η b x i = _
    simp only [quiet_apply, driftAt, Complex.ofReal_zero, zero_div, zero_smul,
      sub_zero, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      star_div₀, star_ofNat, Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, one_mul, mul_one]
    rw [show (b:ℂ) • x i = ((b:ℂ)/2) • x i + ((b:ℂ)/2) • x i by
      rw [← add_smul, add_halves]]
    abel
  rw [h]
  apply ((hx i).smul (show (0:ℂ) ≤ b from ⟨hb, rfl⟩)).add
  apply Matrix.nonneg_iff_posSemidef.mp
  unfold gain
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [← smul_sub, ← sub_smul, ← Complex.ofReal_sub]
  have hw : 0 ≤ keep 0 c - keep η c := by unfold keep; split <;> linarith
  exact Matrix.nonneg_iff_posSemidef.mpr ((((hx j).mul_mul_conjTranspose_same
    (jumps Γ β κ c)).smul (show (0:ℂ) ≤ ((keep 0 c - keep η c : ℝ) : ℂ) from
      ⟨hw, rfl⟩)).smul (show (0:ℂ) ≤ P.step c j i from ⟨P.pos c j i, rfl⟩))

/-- For each jump and starting momentum, the three entries of next
give destinations for emission cosines −1, 0 and 1. Multiple cosines
may yield the same label, for instance at a boundary. -/
def Model.three [DecidableEq σ] (shift : σ → ℝ) (next : Fin 3 → σ → Fin 3 → σ) :
    Model σ where
  shift := shift
  step c i j := ((if next c i 0 = j then 1 else 0) +
    (if next c i 1 = j then 4 else 0) + (if next c i 2 = j then 1 else 0)) / 6
  pos _ _ _ := by split_ifs <;> norm_num
  row c i := by
    rw [← Finset.sum_div]
    simp [Finset.sum_add_distrib]
    norm_num

end
end PhyslibColdAtoms.Doppler.ShelvingMotion
