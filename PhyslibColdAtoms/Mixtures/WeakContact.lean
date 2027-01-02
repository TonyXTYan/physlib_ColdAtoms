/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.FiniteRates

/-!
# The collision coefficient from exact finite evolutions

## Overview

Multiply the contact interaction by a real number ε. At fixed time and for
a finite set of modes, divide each exact transition probability by ε².
Its limit as ε tends to zero is the squared first-order amplitude. This
identifies the coefficient of the rate directly from the unitary evolution.

## Key results

* `tendsto_scaled_transition` obtains the leading coefficient for one occupation
  change in a finite mixture.
* `tendsto_exactRate` sums the result over the transfers available to a pair.
* `exactRate_mem` bounds the exact rate by 1/t for every finite set of transfers.
* `tendsto_exactRate_time` gives zero if time grows first, even for a growing cut-off.
* `exact_collision_coefficient` gives 4πa² times the relative speed from
  the exact probability divided by ε² and time, then multiplied by volume.

## Hypotheses

There is one atom of each species for the rate statements. The masses and
initial side length are positive. Take the weak-coupling limit first in each
finite system at fixed time. Next remove the transfer cut-off, take the
large-box limit at fixed incident velocities and finally let time grow.
The coefficient does not describe a long-time limit at fixed nonzero coupling.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Constants Filter Real Scattering
open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics
open scoped InnerProductSpace Topology

noncomputable section

section Sector

variable {B F ι : Type*} [Fintype B] [DecidableEq B] [Fintype F] [LinearOrder F]
    [Fintype ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω ħ t : ℝ}

/-- Scaling the contact strength scales its restriction to every particle sector. -/
theorem interaction_scale (Ω ε : ℝ) (n m : ℕ) :
    (interaction P K (ε * g) Ω).onSector n m =
      (ε : ℂ) • (interaction P K g Ω).onSector n m := by
  have he : (interaction P K (ε * g) Ω).hamiltonian =
      (ε : ℂ) • (interaction P K g Ω).hamiltonian := by
    simp [interaction, Coefficients.hamiltonian, block, Finset.smul_sum, smul_smul, mul_assoc]
  ext x
  rw [Coefficients.onSector_apply, he]
  rfl

private lemma norm_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (ε : ℝ) :
    ‖(ε : ℂ) • A‖ = |ε| * ‖A‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma scaled_limit {P C : ℝ} {f : ℝ → ℝ}
    (he : ∀ ε, |f ε - ε ^ 2 * P| ≤ ε ^ 2 * C * (2 * √(ε ^ 2 * P) + ε ^ 2 * C)) :
    Tendsto (fun ε => f ε / ε ^ 2) (𝓝[≠] 0) (𝓝 P) := by
  have hz : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0)).pow 2
  have hm := (((hz.mul_const P).sqrt.const_mul 2).add (hz.mul_const C)).const_mul C
  simp only [zero_mul, sqrt_zero, mul_zero, add_zero] at hm
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hn : ε ^ 2 ≠ 0 := pow_ne_zero 2 (show ε ≠ 0 from hε)
  rw [Real.norm_eq_abs, div_sub' hn, abs_div, abs_of_nonneg (sq_nonneg ε),
    div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) hn.symm)]
  convert he ε using 1
  ring

variable [DecidableEq ι] (εB : B → ℝ) (εF : F → ℝ) {p q : B} {k l : F}

/-- **Weak contact interaction at fixed time.** The coefficient of ε² in the
exact transition probability is the squared first-order amplitude for coupling g.
Both signs of ε and degenerate free energies are allowed. -/
theorem tendsto_scaled_transition (hΩ : 0 < Ω) (hħ : 0 < ħ) (ht : 0 ≤ t)
    (i : Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0) (hk : k ∈ i.1) (hl : l ∉ i.1) :
    let H₀ := (free εB εF).onSector (∑ b, i.2 b) i.1.card
    let V := fun z => (interaction P K z Ω).onSector (∑ b, i.2 b) i.1.card
    let x := incoming i
    let y := outgoing i hpq hp hk hl
    Tendsto (fun ε : ℝ => ‖⟪y, evol ħ (H₀ + V (ε * g)) t x⟫_ℂ‖ ^ 2 / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (‖Transitions.firstAmplitude ħ H₀ (V g) x y t‖ ^ 2)) := by
  intro H₀ V x y
  have h := transition_bound εB εF P K g hΩ hħ ht i hpq hp hk hl
  refine scaled_limit (C := (t * ‖V g‖ / ħ) ^ 2 / 2) fun ε => ?_
  have hε := (transition_bound εB εF P K (ε * g) hΩ hħ ht i hpq hp hk hl).2
  let w := fun z : ℝ => if P q + K l = P p + K k then
    (z / Ω) ^ 2 * (i.2 p : ℝ) * (1 + i.2 q) else 0
  let Δ := εB q + εF l - (εB p + εF k)
  have hw : Transitions.firstProbability ħ t Δ (w (ε * g)) =
      ε ^ 2 * Transitions.firstProbability ħ t Δ (w g) := by
    unfold w Transitions.firstProbability
    split <;> ring
  have hd : (t * ‖V (ε * g)‖ / ħ) ^ 2 / 2 = ε ^ 2 * ((t * ‖V g‖ / ħ) ^ 2 / 2) := by
    unfold V
    rw [interaction_scale, norm_scaled, div_pow, mul_pow, mul_pow, sq_abs]
    ring
  change |‖⟪y, evol ħ (H₀ + V (ε * g)) t x⟫_ℂ‖ ^ 2 -
    Transitions.firstProbability ħ t Δ (w (ε * g))| ≤
    (t * ‖V (ε * g)‖ / ħ) ^ 2 / 2 * (2 * √(Transitions.firstProbability ħ t Δ (w (ε * g))) +
      (t * ‖V (ε * g)‖ / ħ) ^ 2 / 2) at hε
  rw [hw, hd] at hε
  rw [show ‖Transitions.firstAmplitude ħ H₀ (V g) x y t‖ ^ 2 =
    Transitions.firstProbability ħ t Δ (w g) from h.1]
  exact hε

end Sector

/-! ## A finite box -/

variable {m₁ m₂ L t : ℝ}

/-- The exact probability for the transition between the pairs of modes (a,a)
and (b,b). Omit the initial channel as in the leading rate. -/
def exactChannel {d : ℕ} (P K : Fin d → Fin 3 → ℤ) (m₁ m₂ L g t : ℝ) (a b : Fin d) : ℝ :=
  if h : a = b then 0 else
    let n : Label (Fin d) (Fin d) := ({a}, Finsupp.single a 1)
    let εB := fun j => boxEnergy m₁ L (P j)
    let εF := fun j => boxEnergy m₂ L (K j)
    let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
    let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
    let y := outgoing n h (by simp [n]) (k := a) (l := b) (by simp [n]) (by simp [n, Ne.symm h])
    ‖⟪y, evol ℏ (H₀ + V) t (incoming n)⟫_ℂ‖ ^ 2

private theorem tendsto_exactChannel {d : ℕ} (P K : Fin d → Fin 3 → ℤ)
    (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ) (ht : 0 ≤ t) (a b : Fin d) :
    Tendsto (fun ε : ℝ => exactChannel P K m₁ m₂ L (ε * g) t a b / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (channel P K m₁ m₂ L g t a b)) := by
  by_cases h : a = b
  · simp [exactChannel, channel, h]
  simp only [exactChannel, channel, dite_eq_right h]
  exact tendsto_scaled_transition P K g (fun j => boxEnergy m₁ L (P j))
    (fun j => boxEnergy m₂ L (K j)) (pow_pos hL 3) ℏ_pos ht
    ({a}, Finsupp.single a 1) h (by simp) (k := a) (l := b) (by simp) (by simp [Ne.symm h])

/-- Sum the exact transition probabilities for the available momentum transfers
in a finite Hamiltonian and divide by the observation time. -/
def exactRate (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let e := (insert (0 : Fin 3 → ℤ) S).equivFin
  (∑ q ∈ S.attach, exactChannel (fun j => p + labelAt S j) (fun j => i - labelAt S j)
    m₁ m₂ L g t (e ⟨0, Finset.mem_insert_self ..⟩) (e ⟨q.val, Finset.mem_insert_of_mem q.property⟩)) / t

/-- **The leading rate is a weak-coupling coefficient of the exact rate.**
Hold the finite set of modes, the volume and the time fixed. -/
theorem tendsto_exactRate (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    Tendsto (fun ε : ℝ => exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (finiteRate m₁ m₂ L g t p i S)) := by
  let e := (insert (0 : Fin 3 → ℤ) S).equivFin
  have h := tendsto_finsetSum S.attach fun q _ =>
    tendsto_exactChannel (fun j => p + labelAt S j) (fun j => i - labelAt S j) m₁ m₂ hL g ht.le
      (e ⟨0, Finset.mem_insert_self ..⟩) (e ⟨q.val, Finset.mem_insert_of_mem q.property⟩)
  refine (h.div_const t).congr fun ε => ?_
  rw [← Finset.sum_div, div_right_comm]
  rfl

private theorem norm_evol_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (t : ℝ) (x : E) : ‖evol ℏ (A + B) t x‖ = ‖x‖ :=
  norm_evol_apply ℏ (hA.add hB) t x

private theorem exactChannel_sum_le {d : ℕ} (P K : Fin d → Fin 3 → ℤ) (m₁ m₂ : ℝ)
    (hL : 0 < L) (g t : ℝ) (a : Fin d) {α : Type*} (s : Finset α)
    (b : α → Fin d) (hb : Function.Injective b) :
    ∑ q ∈ s, exactChannel P K m₁ m₂ L g t a (b q) ≤ 1 := by
  classical
  let n : Label (Fin d) (Fin d) := ({a}, Finsupp.single a 1)
  let εB := fun j => boxEnergy m₁ L (P j)
  let εF := fun j => boxEnergy m₂ L (K j)
  let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
  let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
  have hH := (free εB εF).selfAdjoint (free_hermitian εB εF) (∑ j, n.2 j) n.1.card
  have hV := (interaction P K g (L ^ 3)).selfAdjoint
    (hermitian P K g (pow_pos hL 3)) (∑ j, n.2 j) n.1.card
  have hx : ‖incoming n‖ = 1 := Fock.norm_ket n
  have hU : ‖evol ℏ (H₀ + V) t (incoming n)‖ = 1 :=
    (norm_evol_sum hH hV t (incoming n)).trans hx
  let ψ : Fock (Fin d) (Fin d) := (evol ℏ (H₀ + V) t (incoming n)).val
  let f : α → Label (Fin d) (Fin d) := fun q => ({b q}, Finsupp.single (b q) 1)
  have hf : Function.Injective f := by
    intro u v huv
    exact hb (by simpa [f] using congrArg Prod.fst huv)
  have ho : Orthonormal ℂ (fun q => Fock.ket (f q)) := by
    rw [orthonormal_iff_ite]
    intro u v
    simp only [Fock.inner_ket, hf.eq_iff]
  calc
    _ ≤ ∑ q ∈ s, ‖⟪Fock.ket (f q), ψ⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [exactChannel]
      split
      · exact sq_nonneg _
      · change ‖⟪Fock.ket (Fock.collisionLabel n a (b q) a (b q)), ψ⟫_ℂ‖ ^ 2 ≤ _
        simp [Fock.collisionLabel, f, n]
    _ ≤ ‖ψ‖ ^ 2 := ho.sum_inner_products_le ψ
    _ = _ := by rw [show ‖ψ‖ = 1 from hU, one_pow]

/-- **Uniform bound from unitarity.** Distinct transfers lead to orthogonal
kets. By Bessel's inequality their exact probabilities sum to at most one,
independently of the number of modes, the volume and the coupling. -/
theorem exactRate_mem (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    exactRate m₁ m₂ L g t p i S ∈ Set.Icc 0 (1 / t) := by
  let e := (insert (0 : Fin 3 → ℤ) S).equivFin
  let b : S → Fin (insert (0 : Fin 3 → ℤ) S).card :=
    fun q => e ⟨q.val, Finset.mem_insert_of_mem q.property⟩
  have hb : Function.Injective b := by
    intro x y h
    have he := e.injective h
    exact Subtype.ext (Subtype.mk.inj he)
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun q _ => ?_) ht.le
    unfold exactChannel
    split
    · exact le_rfl
    · exact sq_nonneg _
  · exact div_le_div_of_nonneg_right (exactChannel_sum_le _ _ m₁ m₂ hL g t
      (e ⟨0, Finset.mem_insert_self ..⟩) S.attach b hb) ht.le

/-- **Time first in the exact system.** With no scaling of the probability,
the exact rate tends to zero, even if the finite transfer set grows with time. -/
theorem tendsto_exactRate_time (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ)
    (p i : Fin 3 → ℤ) (S : ℝ → Finset (Fin 3 → ℤ)) :
    Tendsto (fun t => exactRate m₁ m₂ L g t p i (S t)) atTop (𝓝 0) := by
  have hb := (eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
    exactRate_mem m₁ m₂ hL g ht p i (S t)
  exact squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
    (tendsto_const_nhds.div_atTop tendsto_id)

/-- **Collision coefficient from exact finite systems.** Scale the contact
strength g by ε. Extract the coefficient of ε² at each finite cut-off and
time. Exhaust the transfers, increase the volume and finally take time to
infinity. The two incident velocities remain fixed as the box grows. -/
theorem exact_collision_coefficient (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (p i : Fin 3 → ℤ) (a : ℝ) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun t => limUnder atTop (fun n : ℕ => (n * L) ^ 3 *
      limUnder atTop (fun S => limUnder (𝓝[≠] (0 : ℝ)) (fun ε =>
        exactRate m₁ m₂ (n * L) (ε * g) t (n • p) (n • i) S / ε ^ 2))))
      atTop (𝓝 (4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖)) := by
  intro g
  refine (collision_coefficient h₁ h₂ hL p i a).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hside := mul_pos (Nat.cast_pos.mpr hn) hL
  refine congrArg ((n * L) ^ 3 * ·) (congrArg (limUnder atTop) ?_)
  funext S
  exact (tendsto_exactRate m₁ m₂ hside g ht (n • p) (n • i) S).limUnder_eq.symm

end
end PhyslibColdAtoms.Mixtures.Contact
