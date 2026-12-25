/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PairSettings

/-!
# A flight keeps all scalar products

## Overview

Two pairs that fly through the same pulses keep their scalar product, so what is true of the ends of two flights, such as how far they are apart, is true of their starts. This is how a statement about the counts after the
pulses becomes one about vectors at the start, where the settings of the two atoms can be compared.

## Key results

* `Lasers.Moves.sizeOf₂_eq` : **the number of atoms in all states together stays the same.**
* `PairPulses.add`, `PairPulses.sub` : flights add up.
* `PairPulses.inner_eq` : **a flight keeps the scalar product** of two pairs.

## Hypotheses

Those of `Lasers.Sound`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

section Size

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι]

/-- **The number of atoms in all states together stays the same.** -/
theorem Lasers.Moves.sizeOf₂_eq {L : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hH : L.Hermitian) {T s₀ s₁ : ℝ} {a : ℝ → ι → Packet S} (ha : L.Moves T s₀ s₁ a) {s : ℝ}
    (hs : s ∈ Icc s₀ s₁) : sizeOf₂ (a s) = sizeOf₂ (a s₀) := by
  have d0 : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt (fun s => ∑ i, ‖a s i‖ ^ 2) 0 (Ici s) s := fun s hs => by
    have one : ∀ i, HasDerivWithinAt (fun s => ‖a s i‖ ^ 2) (2 * (⟪a s i, L.push T s (a s) i⟫_ℂ).re) (Ici s) s := fun i => by
      have h1 := (hasDerivWithinAt_pi.1 (ha.deriv s hs)) i
      have h2 := (h1.inner ℂ h1)
      have h3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s h2)
      have ef : (Complex.reCLM ∘ fun s => ⟪a s i, a s i⟫_ℂ) = fun s => ‖a s i‖ ^ 2 := funext fun s => by
        simp only [Function.comp, Complex.reCLM_apply]
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [ef] at h3
      refine h3.congr_deriv ?_
      simp only [Complex.reCLM_apply, Complex.add_re]
      rw [← inner_conj_symm (L.push T s (a s) i), Complex.conj_re]; ring
    have h4 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => one i
    refine h4.congr_deriv ?_
    have h5 := re_inner_push L hL hH T s (a s)
    rw [Complex.re_sum] at h5
    rw [← Finset.mul_sum, h5, mul_zero]
  have c0 : ContinuousOn (fun s => ∑ i, ‖a s i‖ ^ 2) (Icc s₀ s₁) := continuousOn_finsetSum _ fun i _ => (continuousOn_pi.1 ha.cont i).norm.pow 2
  have k := constant_of_has_deriv_right_zero c0 d0 s hs
  rw [sizeOf₂, sizeOf₂]
  exact congrArg Real.sqrt k

lemma sizeOf₂_sq (a : ι → Packet S) : sizeOf₂ a ^ 2 = ∑ i, ‖a i‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The amplitudes of a pair as one vector, with the scalar product in the mean square. -/
noncomputable def asVector (a : ι → Packet S) : PiLp 2 fun _ : ι => Packet S := WithLp.toLp 2 a

lemma norm_asVector (a : ι → Packet S) : ‖asVector a‖ = sizeOf₂ a := (sizeOf₂_eq_norm a).symm

omit [Fintype ι] in
lemma asVector_add (a b : ι → Packet S) : asVector (a + b) = asVector a + asVector b := rfl

omit [Fintype ι] in
lemma asVector_sub (a b : ι → Packet S) : asVector (a - b) = asVector a - asVector b := rfl

/-- The scalar product from the sizes. -/
lemma inner_asVector (a b : ι → Packet S) : ⟪asVector a, asVector b⟫_ℝ = (sizeOf₂ (a + b) ^ 2 - sizeOf₂ (a - b) ^ 2) / 4 := by
  rw [← norm_asVector, ← norm_asVector, asVector_add, asVector_sub, norm_add_sq_real, norm_sub_sq_real]; ring

/-- The scalar product state by state. -/
lemma inner_asVector_eq (a b : ι → Packet S) : ⟪asVector a, asVector b⟫_ℝ = (∑ i, ⟪a i, b i⟫_ℂ).re := by
  rw [inner_asVector, sizeOf₂_sq, sizeOf₂_sq, ← Finset.sum_sub_distrib, Finset.sum_div, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := norm_add_sq (𝕜 := ℂ) (a i) (b i)
  have h2 := norm_sub_sq (𝕜 := ℂ) (a i) (b i)
  simp only [RCLike.re_to_complex] at h1 h2
  rw [Pi.add_apply, Pi.sub_apply, h1, h2]; ring

end Size

section Flights

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂]
  {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {M₁ N₁ : Lasers ι₁ S₁} {M₂ N₂ : Lasers ι₂ S₂} {t t' σ ρ₀ ρ₁ : ℝ} {a b a' b' : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)}

lemma PairPulses.smul (h : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b) (c : ℂ) : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ (c • a) (c • b) :=
  ⟨h.mirror.smul c, h.split.smul c, fun n => by simp only [Pi.smul_apply, h.flight n, map_smul]⟩

/-- **Flights add up.** -/
lemma PairPulses.add (h : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b) (h' : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b') : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ (a + a') (b + b') :=
  ⟨h.mirror.add h'.mirror, h.split.add h'.split, fun n => by simp only [Pi.add_apply, h.flight n, h'.flight n, map_add]⟩

lemma PairPulses.sub (h : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b) (h' : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b') : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ (a - a') (b - b') := by
  have k := h.add (h'.smul (-1))
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using k

variable {A B A' B' : ℝ}

/-- **A pair loses no atoms** in the pulses. -/
theorem PairPulses.size_eq (hM₁ : M₁.OneAtom A B) (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B') (hN₂ : N₂.OneAtom A' B') (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
    (h : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b) : sizeOf₂ (b ρ₁) = sizeOf₂ (a 0) := by
  have p := sound_pair hM₁ hM₂
  have q := sound_pair hN₁ hN₂
  rw [h.split.sizeOf₂_eq q.regular q.hermitian ⟨hρ, le_rfl⟩, show b ρ₀ = _ from funext h.flight,
    sizeOf₂_phase (θ := fun j κ => -(t * (pairLasers M₁ M₂).energy j κ)) (fun j => ((p.regular.energy j).measurable.const_mul _).neg), h.mirror.sizeOf₂_eq p.regular p.hermitian ⟨hσ, le_rfl⟩]

/-- **A flight keeps the scalar product** of two pairs. -/
theorem PairPulses.inner_eq (hM₁ : M₁.OneAtom A B) (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B') (hN₂ : N₂.OneAtom A' B') (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
    (h : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b) (h' : PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b') : ⟪asVector (b ρ₁), asVector (b' ρ₁)⟫_ℝ = ⟪asVector (a 0), asVector (a' 0)⟫_ℝ := by
  have p := (h.add h').size_eq hM₁ hN₁ hM₂ hN₂ hσ hρ
  have q := (h.sub h').size_eq hM₁ hN₁ hM₂ hN₂ hσ hρ
  simp only [Pi.add_apply, Pi.sub_apply] at p q
  rw [inner_asVector, inner_asVector, p, q]

/-- Every start has a flight. -/
theorem exists_pairPulses (hM₁ : M₁.OneAtom A B) (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B') (hN₂ : N₂.OneAtom A' B') (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) (x : ι₁ × ι₂ → Packet (Both S₁ S₂)) :
    ∃ a b, PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b ∧ a 0 = x := by
  have p := sound_pair hM₁ hM₂
  have q := sound_pair hN₁ hN₂
  obtain ⟨a, ha, a0⟩ := Lasers.solvable p.regular p.switched t hσ x
  obtain ⟨b, hb, b0⟩ := Lasers.solvable q.regular q.switched t' hρ (fun n => mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (a σ n))
  exact ⟨a, b, ⟨ha, hb, fun n => congrFun b0 n⟩, a0⟩

end Flights

end PhyslibColdAtoms.Scattering
