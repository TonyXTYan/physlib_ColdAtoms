/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FarLasers
import PhyslibColdAtoms.Scattering.LightTrials

/-!
# The part of the light that turns against the atom

## Overview

A beam of light with the electric field `cos(kx - ωs)` acts on an atom in two ways: it lifts the atom while the atom takes up the momentum `ħk`, near the resonance, and it lifts the atom while the atom gives this momentum to the beam, which is off by about `2ω`. The
rotating-wave approximation leaves the second one out. In the frame that turns with the light it joins states whose energies are at least `G` apart, with `G` about `2ω`. This file takes these couplings into account, for all states of the atom, and shows that they do
little for a large `G`.

## Key results

* `LightAtom.Counter` : these couplings, for the mirror pulse and the splitting pulse. `LightAtom.Counter.Fast` : what the bounds need of them.
* `LightAtom.Counter.lasers` : the lasers of the atom with them.
* `LightAtom.Counter.ideal`, `LightAtom.Counter.near` : **both pulses are still near ideal**, up to `LightAtom.Counter.off`.
* `LightAtom.Counter.uniform` : their profiles are uniformly continuous when the beams are.
* `SixTail.whole_light_trials_two_gaussian_chsh_square` : **two Gaussian atoms in the whole light reach `S > 2√2 - δ - ε - C' g/l`**.

## Hypotheses

Those of `LightAtom`, with a finite number of states.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. How fast light changes an atom -/

section Rate

variable {ρ ε : Type} [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : LightFields} {φ₁ φ₂ : ℝ} {E : Fin 2 ⊕ ρ → Space3 → ℝ} {Q : Lasers ε Space3} {T s₀ : ℝ} {h : Space3 → ℝ}

/-- **The light changes an atom at most at the rate `2w + a`.** `w` bounds the couplings of the light, and `a` what else goes on among the states in `ε`. -/
lemma norm_light_turnRate_le (R : Rungs r m) {w a : ℝ} (w0 : 0 ≤ w) (hQ : ∀ s v x, ‖vec (through (fun e e' => Q.strength e e' s * Q.profile e e' v) x)‖ ≤ a * ‖vec x‖) {u : Space3 → Space3} {κ : Space3} {s : ℝ} (hs : s ∈ Ico s₀ (s₀ + T))
    (field : (F.w₁ + F.w₂) / 2 * |F.shape (s - s₀)| * |h (u κ)| ≤ w) (a0 : 0 ≤ a) (x : EuclideanSpace ℂ (Fin 2 ⊕ (ρ ⊕ ε))) : ‖(lightLasers F φ₁ φ₂ E Q r m T s₀ h).turnRate u s κ x‖ ≤ (2 * w + a) * ‖x‖ := by
  obtain ⟨c, hc⟩ : ∃ c, c = F.coupleAt φ₁ φ₂ r m s₀ (h (u κ)) s := ⟨_, rfl⟩
  have b := band_couple (F := F) (φ₁ := φ₁) (φ₂ := φ₂) R (x := F.shape (s - s₀) * h (u κ)) (w := w) (by rwa [abs_mul, ← mul_assoc])
  have ec : c = fun k i => F.couple φ₁ φ₂ r m k i * ((F.shape (s - s₀) * h (u κ) / 2 : ℝ) : ℂ) := by
    rw [hc]; funext k i; rw [LightFields.coupleAt]; congr 2; ring
  have b1 : Band c w := by rw [ec]; exact band_of_sums w0 b.1 b.2
  have b2 : Band (fun i k => conj (c k i)) w := by rw [ec]; exact band_flip w0 b.1 b.2
  obtain ⟨En, hEn⟩ : ∃ En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ, En = fun i => allEnergies E Q.energy i κ := ⟨_, rfl⟩
  have part : ∀ {d : Fin 2 ⊕ (ρ ⊕ ε) → Fin 2 ⊕ (ρ ⊕ ε) → ℂ}, Band d w → ‖vec fun i => ∑ j, d i j * ph (s * (En i - En j)) * x j‖ ≤ w * ‖x‖ := fun {d} hd => by
    have k := hd.norm_le (q := fun i j => d i j * ph (s * (En i - En j))) (r := 1) (fun j => x j) (fun i j => by rw [one_mul, norm_mul, norm_mul, norm_ph, mul_one]) zero_le_one
    rw [one_mul] at k
    exact k
  -- the rest, with the free phases taken out
  have rest : ‖vec (through (fun i j => onFar (fun e e' => Q.strength e e' s * Q.profile e e' (u κ)) i j * ph (s * (En i - En j))) fun j => x j)‖ ≤ a * ‖x‖ := by
    have e1 : (through (fun i j => onFar (fun e e' => Q.strength e e' s * Q.profile e e' (u κ)) i j * ph (s * (En i - En j))) fun j => x j) =
        fun i => ph (s * En i) * through (onFar fun e e' => Q.strength e e' s * Q.profile e e' (u κ)) (fun j => ph (-(s * En j)) * x j) i := by
      funext i
      simp only [through, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show s * (En i - En j) = s * En i + -(s * En j) by ring, ph_add]; ring
    have e2 : ∀ (y : Fin 2 ⊕ (ρ ⊕ ε) → ℂ) (θ : Fin 2 ⊕ (ρ ⊕ ε) → ℝ), ‖vec fun i => ph (θ i) * y i‖ = ‖vec y‖ := fun y θ => by simp [norm_vec, norm_ph]
    rw [e1, e2, norm_through_onFar]
    refine (hQ s (u κ) _).trans (mul_le_mul_of_nonneg_left ?_ a0)
    have e3 : ‖x‖ = ‖vec fun i => ph (-(s * En i)) * x i‖ := (e2 _ _).symm
    rw [e3, norm_vec, norm_vec, Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine Real.sqrt_le_sqrt ?_
    have p1 : 0 ≤ ∑ i : Fin 2, ‖ph (-(s * En (.inl i))) * x (.inl i)‖ ^ 2 := by positivity
    have p2 : 0 ≤ ∑ i : ρ, ‖ph (-(s * En (.inr (.inl i)))) * x (.inr (.inl i))‖ ^ 2 := by positivity
    linarith
  have e : (lightLasers F φ₁ φ₂ E Q r m T s₀ h).turnRate u s κ x = (-Complex.I) • ((vec fun i => ∑ j, c i j * ph (s * (En i - En j)) * x j) + vec fun i => ∑ j, conj (c j i) * ph (s * (En i - En j)) * x j) +
      vec (through (fun i j => onFar (fun e e' => Q.strength e e' s * Q.profile e e' (u κ)) i j * ph (s * (En i - En j))) fun j => x j) := by
    ext i
    simp only [Lasers.turnRate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, through]
    rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Lasers.rate, ← mul_assoc, light_apply, ite_eq_left hs, hc, hEn]
    simp only [LightFields.coupleAt, map_mul, Complex.conj_ofReal, lightLasers]
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have := norm_add_le (vec fun i => ∑ j, c i j * ph (s * (En i - En j)) * x j) (vec fun i => ∑ j, conj (c j i) * ph (s * (En i - En j)) * x j)
  linarith [part b1, part b2]

end Rate

/-! ## B. The atom -/

namespace LightAtom

variable {A : FlyingAtom} {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}

/-- The lasers of the mirror pulse, without the part that turns against the atom. -/
noncomputable def mirrorLight (ℓ : LightAtom A r m) : Lasers (Fin 2 ⊕ (ρ ⊕ ε)) Space3 := lightLasers ℓ.mirror A.χ 0 (A.rungEnergy r) ℓ.around r m A.mirror.duration 0 fun v => √(A.mirrorProfile v)

/-- The lasers of the splitting pulse, without the part that turns against the atom. -/
noncomputable def splitLight (ℓ : LightAtom A r m) (φ : ℝ) : Lasers (Fin 2 ⊕ (ρ ⊕ ε)) Space3 :=
  lightLasers ℓ.split (φ + A.freq * A.delay) 0 (A.rungEnergy r) (ℓ.around' φ) r m A.split.duration (A.mirror.duration + A.delay) fun v => √(A.splitProfile v)

/-- **The part of the light that turns against the atom**: its couplings between all states of the atom, in the mirror pulse and in the splitting pulse with the laser phase `φ`. They join other pairs of states than the rest of the light does. -/
structure Counter (ℓ : LightAtom A r m) where
  mirror : Fin 2 ⊕ (ρ ⊕ ε) → Fin 2 ⊕ (ρ ⊕ ε) → ℂ
  split : ℝ → Fin 2 ⊕ (ρ ⊕ ε) → Fin 2 ⊕ (ρ ⊕ ε) → ℂ
  mirror_apart : ℓ.mirrorLight.Apart mirror
  split_apart : ∀ φ, (ℓ.splitLight φ).Apart (split φ)

namespace Counter

variable {ℓ : LightAtom A r m} [Fintype ρ] [Fintype ε]

/-- **What the bounds need**, for momenta in `D₁`: the couplings of each state are at most those of the two beams, the states that they join have energies at least `G` apart, and the states in `ε` change among each other at most at the rate `a`. -/
structure Fast (x : ℓ.Counter) (D₁ : Set Space3) (a G : ℝ) : Prop where
  mirror_row : ∀ i, ∑ j, ‖x.mirror i j‖ ≤ ℓ.mirror.w₁ + ℓ.mirror.w₂
  split_row : ∀ φ i, ∑ j, ‖x.split φ i j‖ ≤ ℓ.split.w₁ + ℓ.split.w₂
  mirror_gap : ∀ κ ∈ D₁, ∀ i j, x.mirror i j ≠ 0 → G ≤ |allEnergies (A.rungEnergy r) ℓ.around.energy i κ - allEnergies (A.rungEnergy r) ℓ.around.energy j κ|
  split_gap : ∀ φ, ∀ κ ∈ D₁, ∀ i j, x.split φ i j ≠ 0 → G ≤ |allEnergies (A.rungEnergy r) ℓ.around.energy i κ - allEnergies (A.rungEnergy r) ℓ.around.energy j κ|
  around_le : ∀ s v y, ‖vec (through (fun e e' => ℓ.around.strength e e' s * ℓ.around.profile e e' v) y)‖ ≤ a * ‖vec y‖
  around'_le : ∀ φ s v y, ‖vec (through (fun e e' => (ℓ.around' φ).strength e e' s * (ℓ.around' φ).profile e e' v) y)‖ ≤ a * ‖vec y‖
  a_nonneg : 0 ≤ a
  G_pos : 0 < G

variable [DecidableEq ρ] [DecidableEq ε] (x : ℓ.Counter) {D₁ : Set Space3} {B w w' V β Y gM gS a G : ℝ}

/-- **The lasers of the atom with all of the light.** -/
noncomputable def lasers (c : ℓ.Beams D₁ B w w' V β Y gM gS) : AtomLasers A (ρ ⊕ ε) Unit (max 1 B) where
  energy := c.lasers.energy
  continuous_energy := c.lasers.continuous_energy
  energy_two := c.lasers.energy_two
  mirror _ := ℓ.mirrorLight.withFar x.mirror (fun s => ℓ.mirror.shape s / 2) 0 A.mirror.duration fun v => √(A.mirrorProfile v)
  split _ φ := (ℓ.splitLight φ).withFar (x.split φ) (fun s => ℓ.split.shape s / 2) (A.mirror.duration + A.delay) A.split.duration fun v => √(A.splitProfile v)
  mirror_energy _ := c.lasers.mirror_energy ()
  split_energy _ φ := c.lasers.split_energy () φ
  one _ φ := by
    obtain ⟨M, h₁, h₂⟩ := c.lasers.one () φ
    have root : ∀ {g : ℝ}, g ≤ B → |√g| ≤ max 1 B := fun {g} hg => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.2 ⟨le_max_of_le_left zero_le_one, (hg.trans (le_max_right 1 B)).trans ?_⟩
      nlinarith [le_max_left 1 B]
    obtain ⟨M₁, q₁⟩ := x.mirror_apart.oneAtom (p := fun s => ℓ.mirror.shape s / 2) (s₀ := 0) (T := A.mirror.duration) (h := fun v => √(A.mirrorProfile v)) h₁ (ℓ.mirror.continuous_shape.div_const 2) A.continuous_mirrorProfile.sqrt fun v => root (c.mirror_le _)
    obtain ⟨M₂, q₂⟩ := (x.split_apart φ).oneAtom (p := fun s => ℓ.split.shape s / 2) (s₀ := A.mirror.duration + A.delay) (T := A.split.duration) (h := fun v => √(A.splitProfile v)) h₂ (ℓ.split.continuous_shape.div_const 2) A.continuous_splitProfile.sqrt fun v => root (c.split_le _)
    exact ⟨max M₁ M₂, ⟨⟨q₁.regular.mono (le_max_left _ _) le_rfl, q₁.nonneg.trans (le_max_left _ _), q₁.hermitian, q₁.switched⟩, q₁.bound, q₁.diag⟩,
      ⟨⟨q₂.regular.mono (le_max_right _ _) le_rfl, q₂.nonneg.trans (le_max_right _ _), q₂.hermitian, q₂.switched⟩, q₂.bound, q₂.diag⟩⟩
  turn := c.lasers.turn
  norm_turn := c.lasers.norm_turn

variable (ℓ) in
/-- **How far the two pulses are off**, with the part of the light that turns against the atom. -/
noncomputable def off (w w' V β Y a G : ℝ) : ℝ := ℓ.off w w' V β Y + (2 * farOff (2 * w + a) w w' G A.mirror.duration + 4 * farOff (2 * w + a) w w' G A.split.duration)

variable {x} (c : ℓ.Careful D₁ B w w' V β Y gM gS) (f : x.Fast D₁ a G)
include c f

omit [DecidableEq ρ] [DecidableEq ε] in
lemma farOff_nonneg {T : ℝ} (T0 : 0 ≤ T) : 0 ≤ farOff (2 * w + a) w w' G T :=
  PhyslibColdAtoms.Scattering.farOff_nonneg (by linarith [c.w_nonneg, f.a_nonneg]) c.w_nonneg c.w'_nonneg f.G_pos T0

/-- **Both pulses of the whole light are near ideal.** -/
theorem ideal {σ ρ₀ ρ' : ℝ} (h : A.mirror.duration ≤ σ) (h0 : ρ₀ ≤ A.mirror.duration + A.delay) (h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ') :
    (x.lasers c.toBeams).Ideal D₁ σ ρ₀ ρ' (lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil A.mirror.duration + Y + farOff (2 * w + a) w w' G A.mirror.duration)
      (lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil A.split.duration + Y + farOff (2 * w + a) w w' G A.split.duration) := by
  have w0 := c.w_nonneg
  have a0 := f.a_nonneg
  have root : ∀ {g : ℝ}, g ≤ B → |√g| ≤ max 1 B := fun {g} hg => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨le_max_of_le_left zero_le_one, (hg.trans (le_max_right 1 B)).trans ?_⟩
    nlinarith [le_max_left 1 B]
  have rB : ∀ {g : ℝ}, g ≤ B → |√g| ≤ √B := fun {g} hg => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hg
  have fit : ∀ {F : LightFields} {y g z : ℝ}, g ≤ B → (F.w₁ + F.w₂) / 2 * |y| * √B ≤ z → (F.w₁ + F.w₂) / 2 * |y| * |√g| ≤ z := fun {F y g z} hg hz => by
    have := F.w₁_nonneg; have := F.w₂_nonneg
    exact (mul_le_mul_of_nonneg_left (rB hg) (by positivity)).trans hz
  have fit' : ∀ {F : LightFields} {y g z : ℝ}, g ≤ B → (F.w₁ + F.w₂) / 2 * |y| * √B ≤ z → (F.w₁ + F.w₂) * (|y / 2| * |√g|) ≤ z := fun {F y g z} hg hz => by
    refine le_trans (le_of_eq ?_) (fit hg hz)
    rw [abs_div, abs_two]; ring
  refine ⟨_, _, norm_ph _, norm_ph _, fun _ => rfl, fun i => ?_, fun φ d => ?_⟩
  · obtain ⟨M, h₁, -⟩ := c.toBeams.lasers.one () 0
    exact NearIdeal.withFar (L := ℓ.mirrorLight) (p := fun s => ℓ.mirror.shape s / 2) (p' := fun s => ℓ.mirror.slope s / 2) (s₀ := 0) (T := A.mirror.duration) (w₀ := ℓ.mirror.w₁ + ℓ.mirror.w₂) x.mirror_apart h₁ (fun s => (ℓ.mirror.deriv s).div_const 2)
      A.continuous_mirrorProfile.sqrt (fun v => root (c.mirror_le _)) (A.continuous_velocity i).measurable A.mirror.duration_nonneg le_rfl (by rwa [zero_add]) (add_nonneg ℓ.mirror.w₁_nonneg ℓ.mirror.w₂_nonneg) f.mirror_row (by linarith) f.G_pos
      (fun s hs κ _ => fit' (c.mirror_le _) (c.mirror_field s hs)) (fun s hs κ _ => fit' (c.mirror_le _) (c.mirror_slope s hs)) f.mirror_gap
      (fun s hs κ _ y => norm_light_turnRate_le ℓ.rungs w0 f.around_le hs (fit (c.mirror_le _) (c.mirror_field (s - 0) ⟨by linarith [hs.1], by linarith [hs.2]⟩)) a0 y) (c.near_mirror h i)
  · obtain ⟨M, -, h₂⟩ := c.toBeams.lasers.one () φ
    exact NearIdeal.withFar (L := ℓ.splitLight φ) (p := fun s => ℓ.split.shape s / 2) (p' := fun s => ℓ.split.slope s / 2) (s₀ := A.mirror.duration + A.delay) (T := A.split.duration) (w₀ := ℓ.split.w₁ + ℓ.split.w₂) (x.split_apart φ) h₂ (fun s => (ℓ.split.deriv s).div_const 2)
      A.continuous_splitProfile.sqrt (fun v => root (c.split_le _)) (((A.continuous_velocity d.1).add (A.continuous_velocity d.2)).const_smul (1 / 2 : ℝ)).measurable A.split.duration_nonneg h0 h1 (add_nonneg ℓ.split.w₁_nonneg ℓ.split.w₂_nonneg) (f.split_row φ)
      (by linarith) f.G_pos (fun s hs κ _ => fit' (c.split_le _) (c.split_field s hs)) (fun s hs κ _ => fit' (c.split_le _) (c.split_slope s hs)) (fun κ hκ i j hc => by
        have k := f.split_gap φ κ hκ i j hc
        rw [← ℓ.energy_eq φ] at k; exact k)
      (fun s hs κ _ y => norm_light_turnRate_le ℓ.rungs w0 (f.around'_le φ) hs (fit (c.split_le _) (c.split_field (s - (A.mirror.duration + A.delay)) ⟨by linarith [hs.1], by linarith [hs.2]⟩)) a0 y) (c.near_split h0 h1 φ d)

omit [DecidableEq ρ] [DecidableEq ε] in
lemma off_nonneg : 0 ≤ off ℓ w w' V β Y a G := by
  have := farOff_nonneg c f A.mirror.duration_nonneg; have := farOff_nonneg c f A.split.duration_nonneg; have := c.off_nonneg
  unfold off; positivity

end Counter

namespace Counter

variable {A₁ A₂ : FlyingAtom} {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁] [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ}
  {ℓ₁ : LightAtom A₁ r₁ m₁} {ℓ₂ : LightAtom A₂ r₂ m₂} {x₁ : ℓ₁.Counter} {x₂ : ℓ₂.Counter} {D₁ D₂ : Set Space3} {B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ σ ρ₀ ρ' : ℝ}

/-- **The whole light on a pair of atoms is near ideal.** -/
theorem near (c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂) (f₁ : x₁.Fast D₁ a₁ G₁) (f₂ : x₂.Fast D₂ a₂ G₂) (I : InTime A₁ A₂ B σ ρ₀ ρ') {D : Set (Both Space3 Space3)}
    (hD : ∀ κ ∈ D, κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) : (x₁.lasers c₁.toBeams).Near (x₂.lasers c₂.toBeams) D σ ρ₀ ρ' (off ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ + off ℓ₂ w₂ w₂' V₂ β₂ Y₂ a₂ G₂) := by
  have I' : InTime A₁ A₂ (max 1 B) σ ρ₀ ρ' := ⟨I.ne₁, I.ne₂, fun κ => ⟨(I.beam κ).1.trans (le_max_right _ _), (I.beam κ).2.1.trans (le_max_right _ _), (I.beam κ).2.2.1.trans (le_max_right _ _), (I.beam κ).2.2.2.trans (le_max_right _ _)⟩,
    I.mirror₁, I.mirror₂, I.before₁, I.before₂, I.after₁, I.after₂⟩
  have p₁ := c₁.lightOff_nonneg A₁.mirror.duration_nonneg; have p₂ := c₂.lightOff_nonneg A₂.mirror.duration_nonneg
  have q₁ := c₁.lightOff_nonneg A₁.split.duration_nonneg; have q₂ := c₂.lightOff_nonneg A₂.split.duration_nonneg
  have s₁ := c₁.shift_nonneg; have s₂ := c₂.shift_nonneg
  have k₁ := farOff_nonneg c₁ f₁ A₁.mirror.duration_nonneg; have k₂ := farOff_nonneg c₂ f₂ A₂.mirror.duration_nonneg
  have j₁ := farOff_nonneg c₁ f₁ A₁.split.duration_nonneg; have j₂ := farOff_nonneg c₂ f₂ A₂.split.duration_nonneg
  have e : off ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ + off ℓ₂ w₂ w₂' V₂ β₂ Y₂ a₂ G₂ =
      2 * ((lightOff w₁ w₁' |ℓ₁.mirror.D| (V₁ + 5 * A₁.recoil + β₁) A₁.recoil A₁.mirror.duration + Y₁ + farOff (2 * w₁ + a₁) w₁ w₁' G₁ A₁.mirror.duration) +
        (lightOff w₂ w₂' |ℓ₂.mirror.D| (V₂ + 5 * A₂.recoil + β₂) A₂.recoil A₂.mirror.duration + Y₂ + farOff (2 * w₂ + a₂) w₂ w₂' G₂ A₂.mirror.duration)) +
      4 * ((lightOff w₁ w₁' |ℓ₁.mirror.D| (V₁ + 5 * A₁.recoil + β₁) A₁.recoil A₁.split.duration + Y₁ + farOff (2 * w₁ + a₁) w₁ w₁' G₁ A₁.split.duration) +
        (lightOff w₂ w₂' |ℓ₂.mirror.D| (V₂ + 5 * A₂.recoil + β₂) A₂.recoil A₂.split.duration + Y₂ + farOff (2 * w₂ + a₂) w₂ w₂' G₂ A₂.split.duration)) := by
    rw [off, off, LightAtom.off, LightAtom.off]; ring
  rw [e]
  intro t ht φ₁ φ₂ x hx a₂ b₂ h start ε hε
  exact (ideal c₁ f₁ I.mirror₁ I.before₁ I.after₁).near (ideal c₂ f₂ I.mirror₂ I.before₂ I.after₂) (by positivity) (by positivity) I' hD ht hx h start hε

/-- **The whole light has uniformly continuous profiles** when the beams do. -/
lemma uniform (c : ℓ₁.Beams D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (h : ℓ₁.Even) : (x₁.lasers c).Uniform () :=
  ⟨uniform_withFar (fun s => ℓ₁.mirror.shape s / 2) 0 A₁.mirror.duration (c.uniform h).mirror (uniformContinuous_mirrorProfile h.mirror), fun φ => uniform_withFar (fun s => ℓ₁.split.shape s / 2) (A₁.mirror.duration + A₁.delay) A₁.split.duration ((c.uniform h).split φ) (uniformContinuous_splitProfile h.split)⟩

end Counter

end LightAtom

/-! ## C. Two atoms that collide -/

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **Two Gaussian atoms with excited states reach `S > 2√2 - δ - ε - C' g/l` in the whole light of the beams**, without the rotating-wave approximation for the beams. `y₁` and `y₂` are the parts of the light that turn against the atoms. They join states whose energies are at least `G₁` or `G₂`
apart, which is about twice the frequency of the light. The pulses are off by `LightAtom.Counter.off`, which is that of `LightAtom` and a further part that falls like `1/G`. All else is as in `light_trials_two_gaussian_chsh_square`: excited states that go on to others, a force between the
atoms of a pair, and several pairs in each trial. -/
theorem whole_light_trials_two_gaussian_chsh_square (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → w < ‖k • (n : Space3) - k • (n₀ : Space3)‖ → w < ‖k • (n' : Space3) - k • (n₀ : Space3)‖ → (x₁ ≠ x₂ → w < k) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ ε > (0 : ℝ), ∀ g ≥ (0 : ℝ), ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁] [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ}
          {ℓ₁ : LightAtom (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) r₁ m₁} {ℓ₂ : LightAtom (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₂ m₂}
          {y₁ : ℓ₁.Counter} {y₂ : ℓ₂.Counter} {C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ : ℝ}, ℓ₁.Even → ℓ₂.Even →
          y₁.Fast ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) a₁ G₁ → y₂.Fast ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) a₂ G₂ →
          (LightAtom.Counter.off ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ + LightAtom.Counter.off ℓ₂ w₂ w₂' V₂ β₂ Y₂ a₂ G₂) ^ 2 ≤ δ / 60 →
        ∀ (c₁ : ℓ₁.Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁)
          (c₂ : ℓ₂.Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂),
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {χ' : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ m i, χ' m i =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (cell M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) i) (Φ m) i κ) →
        ∀ (W : PairForce (Fin 2 ⊕ (ρ₁ ⊕ ε₁)) (Fin 2 ⊕ (ρ₂ ⊕ ε₂))) (d₁ : ρ₁ ⊕ ε₁ → ℤ) (d₂ : ρ₂ ⊕ ε₂ → ℤ) {a c b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ ε₁)) × (Fin 2 ⊕ (ρ₂ ⊕ ε₂)) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m, (y₁.lasers c₁).ForcedFlight (y₂.lasers c₂) W () () (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ φ₁ φ₂ m, a φ₁ φ₂ m 0 = extend (χ' m)) →
        ∀ᶠ m in atTop, ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
          2 * √2 - δ - ε - C' * g / l <
            trialS (Measure.dirac ()) ρ e₁ e₂ (fun φ₁ φ₂ _ => pairLaw d₁ d₂ (b φ₁ φ₂ m ρ')) (rungSet (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)))
            α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.near_trials_two_gaussian_chsh_square h0 ha hδ hδ'
  refine ⟨ε₀, hε₀, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hwk => ?_⟩
  have hnn : n ≠ n' := fun h => by rw [h, sub_self, norm_zero] at hw2; linarith
  have hp : k • (n : Space3) ≠ k • (n' : Space3) := fun h => hnn (Subtype.ext (smul_right_injective Space3 hk.1.ne' h))
  obtain ⟨C', C0, D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hw2 hq hn hn' hwk
  refine ⟨C', C0, D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h4⟩ := h3 hl hlt E hE hE' χ hr₀ T₁ T₂ hT
  refine ⟨min η₀ ((‖k • (n' : Space3) - k • (n : Space3)‖ - 2 * w) / 2), lt_min hη₀ (by linarith), fun η hη => ?_⟩
  obtain ⟨α, h5⟩ := h4 η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hη2 : 2 * (w + η) ≤ ‖k • (n' : Space3) - k • (n : Space3)‖ := by have := hη.2.trans_le (min_le_right _ _); linarith
  refine ⟨α, fun ε hε g g0 B hB ρ₁ ρ₂ ε₁ ε₂ _ _ _ _ _ _ _ _ r₁ r₂ m₁ m₂ ℓ₁ ℓ₂ y₁ y₂ C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ v₁ v₂ f₁ f₂ off c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ χ' start W d₁ d₂ a c b fly begins => ?_⟩
  have beam := fun κ => (⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩ : _ ∧ _ ∧ _ ∧ _)
  obtain ⟨u₁, u₂⟩ := careful_of_beams hp hη2 c₁ c₂
  exact h5 ε hε g g0 B hB (LightAtom.Counter.uniform c₁ v₁) (LightAtom.Counter.uniform c₂ v₂) (FlyingAtom.c_pos _) ℓ₁.kinetic₁_energies ℓ₂.kinetic₁_energies beam g₁ g₂ j₁ j₂ g₃ g₄ (add_nonneg (LightAtom.Counter.off_nonneg u₁ f₁) (LightAtom.Counter.off_nonneg u₂ f₂)) off
    (LightAtom.Counter.near u₁ u₂ f₁ f₂ ⟨hp, fun h => hp (neg_injective h), beam, g₁, g₂, j₁, j₂, g₃, g₄⟩ fun κ hκ => ⟨⟨κ, hκ, rfl⟩, κ, hκ, rfl⟩) ht hΦ start W d₁ d₂ fly begins

end SixTail

end PhyslibColdAtoms.Scattering
