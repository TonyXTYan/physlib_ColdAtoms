/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.ContactTransition

/-!
# Exact momentum conservation for contact scattering

## Overview

The plane-wave integral permits only transfers with equal incoming and outgoing
total momentum. Each such term commutes with every component of total momentum.
On the finite sector this commutation passes to the exponential, so the selection
rule holds through any number of collisions.

## Key results

* `momentum_commutes` gives conservation of each component under the full evolution.
* `forbidden` proves that a transfer with the wrong total momentum has exactly zero
  amplitude at every time.

## Hypotheses

Both species have finitely many modes in a periodic box of positive volume.
The free energies are diagonal in the plane-wave basis and the only interaction
is the mixed contact term with a real constant coupling. The momentum components
are given in units of the reciprocal lattice times the reduced Planck constant.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics
open scoped InnerProductSpace

noncomputable section

variable {B F ι : Type*} [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (εB : B → ℝ) (εF : F → ℝ)

private theorem commute_transfer {p q : B} {k l : F}
    (h : εB q + εF l = εB p + εF k) :
    Commute (free εB εF).hamiltonian (Fock.modes.collision p q k l) := by
  refine Fock.ext_ket fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, free_ket, map_smul]
  by_cases hp : i.2 p = 0
  · simp [MixedModes.collision, Fock.modes, Fock.lower, hp]
  by_cases hk : k ∈ i.1
  · by_cases hl : l ∈ i.1.erase k
    · simp [MixedModes.collision, Fock.modes, Fock.lower, Fock.empty, Fock.fill, hk, hl]
    have he := energy_gap εB εF i q hp hk hl
    rw [h, sub_self, sub_eq_zero] at he
    unfold Fock.collisionLabel at he
    simp only [MixedModes.collision, Fock.modes, mul_apply_eq_comp, Fock.lower, Fock.empty,
      Fock.fill, Fock.raise, Fock.op_ket, map_smul, hk, hl, ite_true, ite_false, free_ket, he]
    simp only [smul_comm (energy εB εF i : ℂ)]
  · simp [MixedModes.collision, Fock.modes, Fock.lower, Fock.empty, hk]

private theorem commute_onSector (U V : Coefficients B F)
    (h : Commute U.hamiltonian V.hamiltonian) (n m : ℕ) :
    Commute (U.onSector n m) (V.onSector n m) := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  exact LinearMap.congr_fun h.eq x.val

variable [Fintype ι] [DecidableEq ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ}

/-- Component `a` of total momentum in reciprocal lattice units, summed over all atoms. -/
def momentum (a : ι) : Coefficients B F :=
  free (fun b => (P b a : ℝ)) (fun f => (K f a : ℝ))

private theorem commute_interaction (hΩ : 0 < Ω) (a : ι) :
    Commute (momentum P K a).hamiltonian (interaction P K g Ω).hamiltonian := by
  have h : (interaction P K g Ω).hamiltonian = block (interaction P K g Ω).bf
      (createTwo Fock.raise Fock.fill) (removeTwo Fock.lower Fock.empty) := by
    simp [interaction, Coefficients.hamiltonian, block]
  rw [h, block]
  refine Commute.sum_right _ _ _ fun ⟨q, l⟩ _ =>
    Commute.sum_right _ _ _ fun ⟨p, k⟩ _ => ?_
  rw [coefficient P K g hΩ]
  split
  · rename_i he
    apply Commute.smul_right
    simp only [createTwo, removeTwo, ← mul_assoc]
    exact commute_transfer (fun b => (P b a : ℝ)) (fun f => (K f a : ℝ))
      (p := p) (q := q) (k := k) (l := l) (by
        have ha : P q a + K l a = P p a + K k a := congrFun he a
        exact_mod_cast ha)
  · rw [zero_smul]
    exact Commute.zero_right _

private theorem commute_propagator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A H : E →L[ℂ] E} (h : Commute A H) (ħ t : ℝ) : Commute A (evol ħ H t) := by
  have hc : Commute A ((t : ℂ) • gen ħ H) := (h.smul_right _).smul_right _
  exact hc.exp_right

/-- **Momentum conservation at every time.** A diagonal free term together
with the mixed contact interaction preserves every momentum component. -/
theorem momentum_commutes (hΩ : 0 < Ω) (a : ι) (n m : ℕ) (ħ t : ℝ) :
    Commute ((momentum P K a).onSector n m) (evol ħ
      ((free εB εF).onSector n m + (interaction P K g Ω).onSector n m) t) := by
  have h : Commute (momentum P K a).hamiltonian (free εB εF).hamiltonian := by
    refine Fock.ext_ket fun i => ?_
    simp only [momentum, mul_apply_eq_comp, free_ket, map_smul]
    exact smul_comm _ _ _
  have hc := (commute_onSector _ _ h n m).add_right
    (commute_onSector _ _ (commute_interaction P K g hΩ a) n m)
  exact commute_propagator hc ħ t

/-- **A transfer with unequal total momenta has zero exact amplitude.**
This holds for every strength and duration, even when perturbation theory
gives a large error bound. The occupation change itself must be allowed. -/
theorem forbidden (hΩ : 0 < Ω) (ħ t : ℝ) (i : Label B F) {p q : B} {k l : F}
    (hpq : p ≠ q) (hp : i.2 p ≠ 0) (hk : k ∈ i.1) (hl : l ∉ i.1)
    (hne : P q + K l ≠ P p + K k) :
    let H₀ := (free εB εF).onSector (∑ b, i.2 b) i.1.card
    let V := (interaction P K g Ω).onSector (∑ b, i.2 b) i.1.card
    ⟪outgoing i hpq hp hk hl, evol ħ (H₀ + V) t (incoming i)⟫_ℂ = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  let u := fun b => (P b a : ℝ)
  let v := fun f => (K f a : ℝ)
  let j := Fock.collisionLabel i p q k l
  have hd : (energy u v j : ℂ) ≠ (energy u v i : ℂ) := by
    apply Complex.ofReal_injective.ne
    rw [← sub_ne_zero, show energy u v j - energy u v i = u q + v l - (u p + v k) from
      energy_gap u v i q hp hk (fun h => hl (Finset.mem_of_mem_erase h)), sub_ne_zero]
    change P q a + K l a ≠ P p a + K k a at ha
    unfold u v
    exact_mod_cast ha
  intro H₀ V
  let A := (momentum P K a).onSector (∑ b, i.2 b) i.1.card
  let U := evol ħ (H₀ + V) t
  let y := outgoing i hpq hp hk hl
  have hx : A (U (incoming i)) = (energy u v i : ℂ) • U (incoming i) := by
    have hc : Commute A U := momentum_commutes εB εF P K g hΩ a _ _ ħ t
    rw [← clm_mul_apply, hc.eq, clm_mul_apply]
    exact (congrArg U (sector_eigen u v (incoming i) i rfl)).trans (map_smul U _ _)
  have hy : A y = (energy u v j : ℂ) • y := sector_eigen u v y j rfl
  have he : ⟪A y, U (incoming i)⟫_ℂ = ⟪y, A (U (incoming i))⟫_ℂ :=
    (free u v).symmetric (free_hermitian u v) y (U (incoming i))
  rw [hx, hy] at he
  have e := (inner_smul_left y (U (incoming i)) (energy u v j : ℂ)).symm.trans
    (he.trans (inner_smul_right y (U (incoming i)) (energy u v i : ℂ)))
  rw [Complex.conj_ofReal] at e
  exact (mul_eq_mul_right_iff.mp e).resolve_left hd

end

end PhyslibColdAtoms.Mixtures.Contact
