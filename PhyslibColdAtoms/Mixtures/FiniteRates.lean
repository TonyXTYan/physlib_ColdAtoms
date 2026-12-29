/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.ContactRate
import PhyslibColdAtoms.Scattering.BoxRate

/-!
# The rate coefficient from finite contact Hamiltonians

## Overview

Choose any finite set S of integer momentum transfers. Label the modes of the
first species by p + q and those of the second by i − q for q in S together
with zero. The initial pair has q = 0. Sum the squared first-order amplitudes
to the other pairs of the same total momentum and divide by the observation time.

## Key results

* `relative_shift` gives the same reciprocal spacing for any two masses.
* `finiteRate_eq` evaluates this sum for each finite Hamiltonian.
* `exchange_rate` checks the normalisation for a resonant exchange.
* `tendsto_finiteRate` removes the cut-off at fixed box size and time.
* `tendsto_cubic_rate` increases the volume at fixed time and incident velocities.
* `collision_coefficient` gives 4πa² times the relative speed by taking
  three limits in order.
* `reversal_le_boxRate` and `fixed_box_diverges` show why the volume limit
  matters. At fixed volume a single resonant reversal can make the leading
  rate grow without bound as the observation time increases.

## Hypotheses

There is one atom of each species, a diagonal free Hamiltonian and only the
contact interaction. The masses and the initial side length L are positive.
At fixed time first exhaust the transfers, then take cubes of side nL with
incident labels np and ni. Finally let the time tend to infinity. All rates
use the leading perturbative probability. No uniform control of higher orders
in the cut-off or the volume is assumed or concluded.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Scattering Scattering.RelativeStates Constants Filter Real
open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics.Transitions
open Bogoliubov (kinetic)
open BoxSum (point)
open scoped Topology

noncomputable section

variable {m₁ m₂ L t : ℝ}

/-- The relative wave vector has the direction of the relative velocity. -/
def relativeVector (m₁ m₂ L : ℝ) (p i : Fin 3 → ℤ) : Space3 :=
  (reducedMass m₁ m₂ / (ℏ : ℝ)) • (velocity m₁ L p - velocity m₂ L i)

/-- The length is the wave number entering the free dispersion. -/
theorem norm_relativeVector (h₁ : 0 < m₁) (h₂ : 0 < m₂) (L : ℝ) (p i : Fin 3 → ℤ) :
    ‖relativeVector m₁ m₂ L p i‖ = relative m₁ m₂ L p i := by
  rw [relativeVector, norm_smul, Real.norm_of_nonneg (div_nonneg (reducedMass_pos h₁ h₂).le ℏ_nonneg),
    relative, RelativeStates.incoming, div_mul_eq_mul_div]

/-- **The spacing is 2π/L even at unequal masses.** Momentum conservation
leaves the difference q − p as the only free transfer label. -/
theorem relative_shift (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    {p q i j : Fin 3 → ℤ} (hm : q + j = p + i) :
    relativeVector m₁ m₂ L q j = relativeVector m₁ m₂ L p i + point (2 * π / L) (q - p) := by
  ext d
  have hd : (q d : ℝ) + j d = p d + (i d : ℝ) := by
    exact_mod_cast (show q d + j d = p d + i d from congrFun hm d)
  have hj : (j d : ℝ) = p d + (i d : ℝ) - q d := by linarith
  simp only [relativeVector, velocity, reducedMass, point, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub, hj]
  field_simp
  ring

/-! ## A finite set of transfers -/

/-- A transfer from the pair of modes (a,a) to (b,b) in a finite Hamiltonian.
Staying in the incident pair is excluded from the transition probability. -/
def channel {d : ℕ} (P K : Fin d → Fin 3 → ℤ) (m₁ m₂ L g t : ℝ) (a b : Fin d) : ℝ :=
  if h : a = b then 0 else
    let n : Label (Fin d) (Fin d) := ({a}, Finsupp.single a 1)
    let εB := fun j => boxEnergy m₁ L (P j)
    let εF := fun j => boxEnergy m₂ L (K j)
    let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
    let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
    let y := outgoing n h (by simp [n]) (k := a) (l := b) (by simp [n]) (by simp [n, Ne.symm h])
    ‖firstAmplitude ℏ H₀ V (incoming n) y t‖ ^ 2

private theorem channel_eq {d : ℕ} (s : Fin d → Fin 3 → ℤ) (hs : Function.Injective s)
    {a : Fin d} (ha : s a = 0) (b : Fin d) (p i : Fin 3 → ℤ) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hL : 0 < L) (g : ℝ) (ht : 0 ≤ t) :
    channel (fun j => p + s j) (fun j => i - s j) m₁ m₂ L g t a b =
      BoxSum.transfer (probability (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i)
        (g / L ^ 3) t) (2 * π / L) (s b) := by
  by_cases h : a = b
  · subst b
    simp [channel, ha, BoxSum.transfer]
  change a ≠ b at h
  rw [channel, dite_eq_right h]
  have he : p + s b + (i - s b) = p + s a + (i - s a) := by abel
  have hn : p + s b ≠ p + s a := (add_right_injective p).ne (hs.ne h.symm)
  have hr := mode_probability (fun j => p + s j) (fun j => i - s j) h₁ h₂ hL g ht
    ({a}, Finsupp.single a 1) h (by simp) (by simp [h])
    (i := a) (j := b) (by simp) (by simp [h.symm]) he
  have hn' : s b ≠ 0 := by simpa [ha] using hn
  rw [BoxSum.transfer, ite_eq_right hn', probability]
  have shift := relative_shift h₁ h₂ hL he
  simp only [ha, add_zero, sub_zero, add_sub_cancel_left] at shift hr
  rw [← shift, norm_relativeVector h₁ h₂, norm_relativeVector h₁ h₂]
  exact hr

/-- Number the finitely many transfer labels so that the fermion operators
have a fixed order. The zero label is present even when S omits it. -/
def labelAt (S : Finset (Fin 3 → ℤ)) (j : Fin (insert (0 : Fin 3 → ℤ) S).card) :
    Fin 3 → ℤ := ((insert (0 : Fin 3 → ℤ) S).equivFin.symm j).val

/-- The sum of the first-order probabilities divided by time in a finite box
with a finite set of available transfers. -/
def finiteRate (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let e := (insert (0 : Fin 3 → ℤ) S).equivFin
  (∑ q ∈ S.attach, channel (fun j => p + labelAt S j) (fun j => i - labelAt S j)
    m₁ m₂ L g t (e ⟨0, Finset.mem_insert_self ..⟩) (e ⟨q.val, Finset.mem_insert_of_mem q.property⟩)) / t

/-- **Exact evaluation of the first-order sum** for any finite set of transfers.
The arbitrary enumeration of the fermion modes has disappeared. -/
theorem finiteRate_eq (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) (ht : 0 ≤ t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    finiteRate m₁ m₂ L g t p i S = (∑ q ∈ S, BoxSum.transfer
      (probability (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i)
        (g / L ^ 3) t) (2 * π / L) q) / t := by
  let e := (insert (0 : Fin 3 → ℤ) S).equivFin
  have hs : Function.Injective (labelAt S) := Subtype.val_injective.comp e.symm.injective
  have hz : labelAt S (e ⟨0, Finset.mem_insert_self ..⟩) = 0 := by simp [e, labelAt]
  rw [← Finset.sum_attach S (BoxSum.transfer (probability (reducedMass m₁ m₂)
    (relativeVector m₁ m₂ L p i) (g / L ^ 3) t) (2 * π / L))]
  simp only [finiteRate]
  refine congrArg (fun x : ℝ => x / t) ?_
  apply Finset.sum_congr rfl
  intro q _
  rw [channel_eq (labelAt S) hs hz _ p i h₁ h₂ hL g ht]
  simp [labelAt]

/-- **One resonant transfer.** Distinguishable atoms of equal mass exchange
momenta p and zero. The squared sinc is one, so dividing the leading
probability by t gives (g/L³)² t/ħ². -/
theorem exchange_rate {m : ℝ} (hm : 0 < m) (hL : 0 < L) (g : ℝ) (ht : 0 < t)
    {p : Fin 3 → ℤ} (hp : p ≠ 0) :
    finiteRate m m L g t p 0 {-p} = (g / L ^ 3) ^ 2 * t / ℏ ^ 2 := by
  have hs := relative_shift hm hm hL (p := p) (i := 0) (q := 0) (j := p) (by simp)
  rw [zero_sub] at hs
  have he : ‖relativeVector m m L 0 p‖ = ‖relativeVector m m L p 0‖ := by
    rw [norm_relativeVector hm hm, norm_relativeVector hm hm]
    unfold relative RelativeStates.incoming
    rw [norm_sub_rev]
  rw [finiteRate_eq hm hm hL g ht.le, Finset.sum_singleton, BoxSum.transfer,
    ite_eq_right (neg_ne_zero.mpr hp), probability, ← hs, he, modeProbability, sub_self,
    firstProbability_zero_gap, Complex.norm_real, norm_eq_abs, sq_abs]
  field_simp

/-- **Removing the cut-off.** For each fixed L and t, the sum over finite
sets converges independently of the order in which transfers are included. -/
theorem tendsto_finiteRate (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    (ht : 0 ≤ t) (p i : Fin 3 → ℤ) :
    Tendsto (finiteRate m₁ m₂ L g t p i) atTop
      (𝓝 (boxRate (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) g L t)) := by
  have hs := summable_probabilities (reducedMass_pos h₁ h₂) (relativeVector m₁ m₂ L p i)
    (g / L ^ 3) t (div_pos two_pi_pos hL)
  refine (hs.hasSum.div_const t).congr fun S => ?_
  simpa only [Finset.sum_div] using (finiteRate_eq h₁ h₂ hL g ht p i S).symm

/-! ## A sequence of physical periodic boxes -/

/-- Scaling the incident label and the box side by the same positive integer
leaves the free velocity unchanged. -/
theorem velocity_scale {n : ℕ} (hn : 0 < n) (m L : ℝ) (p : Fin 3 → ℤ) :
    velocity m (n * L) (n • p) = velocity m L p := by
  ext d
  simp only [velocity, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← div_div_eq_mul_div, div_mul_eq_mul_div]
  field_simp

/-- Scale both incoming labels and the side of the cube by the same positive
integer. The incident velocities then agree exactly across the sequence. -/
theorem tendsto_cubic_rate (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (p i : Fin 3 → ℤ) (g t : ℝ) :
    let μ := reducedMass m₁ m₂
    Tendsto (fun n : ℕ => (n * L) ^ 3 * boxRate μ
      (relativeVector m₁ m₂ (n * L) (n • p) (n • i)) g (n * L) t) atTop
      (𝓝 (rate μ 1 (kinetic μ (relative m₁ m₂ L p i)) (fun _ => g) t)) := by
  intro μ
  have h := (tendsto_boxRate (reducedMass_pos h₁ h₂) (relativeVector m₁ m₂ L p i) g t).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hL)
  rw [norm_relativeVector h₁ h₂] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, relativeVector, velocity_scale hn, μ]

/-- **A collision coefficient for two fixed incident plane waves.** Take the
volume limit of the leading sum of transitions before the long-time limit. -/
theorem tendsto_cubic_collision (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (p i : Fin 3 → ℤ) (a : ℝ) :
    let μ := reducedMass m₁ m₂
    Tendsto (fun t => limUnder atTop (fun n : ℕ => (n * L) ^ 3 * boxRate μ
      (relativeVector m₁ m₂ (n * L) (n • p) (n • i)) (speciesCoupling m₁ m₂ a) (n * L) t))
      atTop (𝓝 (4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖)) := by
  intro μ
  have hμ := reducedMass_pos h₁ h₂
  have := ℏ_pos
  have hk : 0 ≤ relative m₁ m₂ L p i := by unfold relative RelativeStates.incoming; positivity
  have h := tendsto_pairRate h₁ h₂ a zero_lt_one hk
  rw [div_one, speed_relative h₁ h₂] at h
  refine h.congr fun t => ?_
  rw [(tendsto_cubic_rate h₁ h₂ hL p i (speciesCoupling m₁ m₂ a) t).limUnder_eq,
    pairRate, div_one]

/-- **The rate coefficient from finite Hamiltonians.** First remove the transfer
cut-off, then increase the volume with incident velocities fixed. Finally take
the long-time limit. Each inner limit exists for positive time and box size. -/
theorem collision_coefficient (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (p i : Fin 3 → ℤ) (a : ℝ) :
    Tendsto (fun t => limUnder atTop (fun n : ℕ => (n * L) ^ 3 *
      limUnder atTop (finiteRate m₁ m₂ (n * L) (speciesCoupling m₁ m₂ a) t (n • p) (n • i))))
      atTop (𝓝 (4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖)) := by
  refine (tendsto_cubic_collision h₁ h₂ hL p i a).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hc := tendsto_cubic_rate h₁ h₂ hL p i (speciesCoupling m₁ m₂ a) t
  rw [hc.limUnder_eq]
  refine Eq.symm (Tendsto.limUnder_eq (hc.congr' ?_))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [(tendsto_finiteRate h₁ h₂ (mul_pos (Nat.cast_pos.mpr hn) hL)
    (speciesCoupling m₁ m₂ a) ht.le (n • p) (n • i)).limUnder_eq]

/-! ## The order of the limits -/

/-- **A resonant lower bound at fixed volume.** With total momentum zero,
the two atoms can reverse their momenta without changing either kinetic
energy. This one transfer contributes a term linear in time to the leading
rate, whatever the two masses. -/
theorem reversal_le_boxRate (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    {p : Fin 3 → ℤ} (hp : p ≠ 0) (g : ℝ) (ht : 0 < t) :
    (g / L ^ 3) ^ 2 / ℏ ^ 2 * t ≤
      boxRate (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p (-p)) g L t := by
  let K := relativeVector m₁ m₂ L p (-p)
  let F := probability (reducedMass m₁ m₂) K (g / L ^ 3) t
  have hs := summable_probabilities (reducedMass_pos h₁ h₂) K (g / L ^ 3) t (div_pos two_pi_pos hL)
  have hq : -p - p ≠ 0 := sub_ne_zero.mpr (neg_ne_self.mpr hp)
  have hshift := relative_shift h₁ h₂ hL (p := p) (i := -p) (q := -p) (j := p) (by abel)
  have hneg (m : ℝ) : velocity m L (-p) = -velocity m L p := by
    ext d
    simp [velocity, neg_div]
  have he : relativeVector m₁ m₂ L (-p) p = -K := by
    simp only [K, relativeVector, hneg, sub_neg_eq_add, ← smul_neg, neg_add]
    abel_nf
  calc
    _ = BoxSum.transfer F (2 * π / L) (-p - p) / t := by
      rw [BoxSum.transfer, ite_eq_right hq]
      unfold F probability K
      rw [← hshift, he, norm_neg, modeProbability, show K = relativeVector m₁ m₂ L p (-p) from rfl,
        sub_self, firstProbability_zero_gap, Complex.norm_real, norm_eq_abs, sq_abs]
      field_simp
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right (hs.le_tsum _ ?_) ht.le
      intro q _
      unfold BoxSum.transfer
      split
      · exact le_rfl
      · unfold probability modeProbability firstProbability
        positivity

/-- **Taking time first fails.** At fixed side length and nonzero coupling
the leading rate itself diverges for an incident pair with opposite nonzero
momenta. This is a statement about the perturbative term alone. -/
theorem fixed_box_diverges (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    {p : Fin 3 → ℤ} (hp : p ≠ 0) {g : ℝ} (hg : g ≠ 0) :
    Tendsto (boxRate (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p (-p)) g L) atTop atTop := by
  have := ℏ_pos
  have hc : 0 < (g / L ^ 3) ^ 2 / ℏ ^ 2 := by positivity
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact reversal_le_boxRate h₁ h₂ hL hp g ht

end
end PhyslibColdAtoms.Mixtures.Contact
