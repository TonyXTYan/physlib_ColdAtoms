/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LightPulse
import PhyslibColdAtoms.Scattering.PathBounds
import PhyslibColdAtoms.Scattering.LadderAtom

/-!
# A flying atom with an excited state, in beams of light

## Overview

An atom flies through a mirror pulse and a splitting pulse. Each pulse is made of two beams of light that couple the atom to an excited state, in each momentum state. Long after the collision each part of the atom is at a known place in
the beams, where a pulse of light is almost an ideal pulse. So the lasers of the atom are near ideal.

## Key results

* `LightAtom` : the atom and its beams.
* `LightAtom.lasers` : its lasers, `LightAtom.near_mirror`, `LightAtom.near_split` : they act on each part of the atom almost as ideal pulses do.
* `LightAtom.near` : **the lasers of a pair of such atoms are near ideal.**

## Hypotheses

Those of `LightPulse`. The mass is that of a slow atom, and the beams don't change during the time in which the light passes the atom.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. One pulse -/

section Pulse

variable {ρ ε : Type} [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε] {r : ρ → ℤ} {m : ε → ℤ} {F : LightFields} {E : Fin 2 ⊕ ρ → Space3 → ℝ} {E' : ε → Space3 → ℝ} {P : PulseShape} {g : Space3 → ℝ}

omit [Fintype ρ] [DecidableEq ρ] in
/-- The amplitudes of an ideal pulse are continuous at all times. -/
lemma continuous_beamMatrix (cE : ∀ i, Continuous (E i)) (cg : Continuous g) (g0 : ∀ v, 0 ≤ g v) {u : Space3 → Space3} (cu : Continuous u) (s₀ φ : ℝ) (κ : Space3) (i j : Fin 2) :
    Continuous fun s => beamMatrix (fun a => E (.inl a)) P s₀ g0 φ u s κ i j := continuous_iff_continuousAt.2 fun s =>
  ((beam_turns (fun a => cE _) cg g0 cu (s - 1) (s + 1)).cont κ i j).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The step from one state to the other, as a step on the ladder. -/
lemma step_eq_hop (φ : ℝ) (i k : Fin 2) : (!![0, ph (-φ); ph φ, 0] : Matrix (Fin 2) (Fin 2) ℂ) i k = hop φ (![0, 1] i) (![0, 1] k) := by
  fin_cases i <;> fin_cases k <;> simp [hop]

/-- **A pulse of light acts on an atom at a known place almost as an ideal pulse.** `g` is the profile of the pulse, so the fields have the profile `√g`. For momenta in `D₁` the light shift differs from that at the strength `g₀` by at most `Y`. -/
theorem light_nearIdeal (R : Rungs r m) (cE : ∀ i, Continuous (E i)) (cE' : ∀ e, Continuous (E' e)) (cg : Continuous g) (g0 : ∀ v, 0 ≤ g v) {B : ℝ} (hB : ∀ v, g v ≤ B)
    (hP : ∀ s, P.strength s = F.w₁ * F.w₂ * F.shape s ^ 2 / (2 * F.D)) {u : Space3 → Space3} (cu : Continuous u) {φ s₀ σ₀ σ₁ : ℝ} (h0 : σ₀ ≤ s₀) (h1 : s₀ + P.duration ≤ σ₁) {D₁ : Set Space3} {w w' ν G g₀ Y : ℝ}
    (field : ∀ s ∈ Icc 0 P.duration, (F.w₁ + F.w₂) / 2 * |F.shape s| * √B ≤ w) (slope : ∀ s ∈ Icc 0 P.duration, (F.w₁ + F.w₂) / 2 * |F.slope s| * √B ≤ w') (hG : 0 < G)
    (gap : ∀ κ ∈ D₁, ∀ j (b : Fin 2), (r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1) → G ≤ |E (.inr j) κ - E (.inl b) κ|) (ν0 : 0 ≤ ν)
    (drift : ∀ κ ∈ D₁, ∀ e (i : Fin 2 ⊕ ρ) n, rungs r i = n → -1 ≤ n → n ≤ 2 → (n = m e ∨ n = m e + 1) → |E' e κ - E i κ + F.D| ≤ ν)
    (shift : ∀ κ ∈ D₁, |F.lightShift s₀ (s₀ + P.duration) (g (u κ)) - F.lightShift s₀ (s₀ + P.duration) g₀| ≤ Y) (b : Fin 2) :
    NearIdeal (lightLasers F φ 0 E E' r m P.duration s₀ fun v => √(g v)) (beamMatrix (fun a => E (.inl a)) P s₀ g0 φ u) u σ₀ σ₁ D₁ b (ph (-F.lightShift s₀ (s₀ + P.duration) g₀)) (lightOff w w' F.D ν G P.duration + Y) := by
  have T0 := P.duration_nonneg
  have h01 : σ₀ ≤ σ₁ := by linarith
  obtain ⟨A, A0, reg⟩ := lightLasers_regular (T := P.duration) (s₀ := s₀) (h := fun v => √(g v)) F φ 0 R cE cE' (cg.sqrt) (H := √B) fun v => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hB v)
  obtain ⟨W, tW, W0⟩ := Lasers.exists_turns reg A0 (measurable_light F φ 0) (fun i j s => (continuous_apply j).continuousAt.comp_continuousWithinAt ((continuous_apply i).continuousAt.comp_continuousWithinAt ((switched_light F φ 0).right s)))
    cu.measurable h01
  refine ⟨W, tW, W0, fun κ hκ => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = beamMatrix (fun a => E (.inl a)) P s₀ g0 φ u := ⟨_, rfl⟩
  have tM : (beam (fun a => E (.inl a)) P s₀ g φ).Turns u σ₀ σ₁ M := by rw [hM]; exact beam_turns (fun a => cE _) cg g0 cu σ₀ σ₁
  have M0 : ∀ s ≤ s₀, M s κ = 1 := fun s hs => by rw [hM]; exact beamMatrix_start _ hs κ
  have H0 := beam_hermitian (S := Space3) (fun a => E (.inl a)) P s₀ g φ
  rw [← hM]
  have q2 : √(g (u κ)) ^ 2 = g (u κ) := Real.sq_sqrt (g0 _)
  have qB : √(g (u κ)) ≤ √B := Real.sqrt_le_sqrt (hB _)
  have w0 : 0 ≤ F.w₁ + F.w₂ := add_nonneg F.w₁_nonneg F.w₂_nonneg
  -- the atom at this place
  have L : InLight F φ 0 r m (fun i => allEnergies E E' i κ) s₀ P.duration (√(g (u κ))) w w' ν G fun s i => M s κ i b := by
    refine ⟨R, Real.sqrt_nonneg _, T0, fun i => ?_, fun s hs i => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, hG, fun j b' hj => gap κ hκ j b' hj, ν0, fun e i n hi hn hn' h => ?_⟩
    · rw [hM]; exact continuous_beamMatrix cE cg g0 cu s₀ φ κ i b
    · refine (tM.deriv s ⟨h0.trans hs.1, hs.2.trans_le h1⟩ κ i b).congr_deriv ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [beam, ite_eq_left hs, step_eq_hop, hP, q2, sub_zero, allEnergies, Sum.elim_inl]
      push_cast; ring
    · exact tM.norm_amplitudes_le H0 (M0 _ h0) b ⟨h0.trans hs.1, hs.2.trans h1⟩
    · exact (mul_le_mul_of_nonneg_left qB (by positivity)).trans (field s hs)
    · exact (mul_le_mul_of_nonneg_left qB (by positivity)).trans (slope s hs)
    · rcases i with a | q | e'
      · exact drift κ hκ e (.inl a) n (by simpa [nearRung, rungs] using hi) hn hn' h
      · exact drift κ hκ e (.inr q) n (by simpa [nearRung, rungs] using hi) hn hn' h
      · simp [nearRung] at hi
  have hw : s₀ ≤ s₀ + P.duration := by linarith
  have offL : ∀ s, s ∉ Ico s₀ (s₀ + P.duration) → ∀ i j, (lightLasers F φ 0 E E' r m P.duration s₀ fun v => √(g v)).strength i j s = 0 := fun s hs i j => by simp only [lightLasers, ite_eq_right hs, Complex.ofReal_zero, mul_zero]
  have offB : ∀ s, s ∉ Ico s₀ (s₀ + P.duration) → ∀ i j, (beam (fun a => E (.inl a)) P s₀ g φ).strength i j s = 0 := fun s hs i j => by simp only [beam, ite_eq_right hs, Complex.ofReal_zero, mul_zero]
  have Ws : W s₀ κ = 1 := (tW.still le_rfl h0 (hw.trans h1) (fun s hs => offL s fun h => by linarith [h.1, hs.2]) κ).trans (W0 κ)
  have We : W σ₁ κ = W (s₀ + P.duration) κ := tW.still (h0.trans hw) h1 le_rfl (fun s hs => offL s fun h => by linarith [h.2, hs.1]) κ
  have Me : M σ₁ κ = M (s₀ + P.duration) κ := tM.still (h0.trans hw) h1 le_rfl (fun s hs => offB s fun h => by linarith [h.2, hs.1]) κ
  have k := L.near (f := fun s i => W s κ i (.inl b)) (continuousOn_pi.2 fun i => (tW.cont κ i (.inl b)).mono (Icc_subset_Icc h0 h1)) (fun s hs => by
      refine (hasDerivWithinAt_pi.2 fun i => tW.deriv s ⟨h0.trans hs.1, hs.2.trans_le h1⟩ κ i (.inl b)).congr_deriv ?_
      funext i
      rw [lightRate]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [lightLasers, ite_eq_left hs, LightFields.coupleAt, map_mul, Complex.conj_ofReal]
      push_cast; ring) (by
      funext i
      rw [Ws]
      rcases i with i | x
      · simp [shifted, LightFields.lightShift, M0 _ le_rfl, Matrix.one_apply, ph_zero]
      · simp [shifted])
  obtain ⟨x, hx⟩ : ∃ x, x = F.lightShift s₀ (s₀ + P.duration) (g (u κ)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = F.lightShift s₀ (s₀ + P.duration) g₀ := ⟨_, rfl⟩
  have sh := shift κ hκ
  rw [← hx, ← hy] at sh
  have col : ‖vec (fun i => M (s₀ + P.duration) κ i b)‖ ≤ 1 := tM.norm_amplitudes_le H0 (M0 _ h0) b ⟨h0.trans hw, h1⟩
  have e : (WithLp.toLp 2 fun j => W σ₁ κ j (.inl b) - ph (-y) * Sum.elim (fun i => M σ₁ κ i b) 0 j : EuclideanSpace ℂ (Fin 2 ⊕ (ρ ⊕ ε))) =
      (vec (fun i => W (s₀ + P.duration) κ i (.inl b)) - vec (shifted F s₀ (√(g (u κ))) (fun s i => M s κ i b) (s₀ + P.duration))) + (ph (-x) - ph (-y)) • vec (Sum.elim (fun i => M (s₀ + P.duration) κ i b) 0) := by
    ext j
    rw [We, Me]
    rcases j with j | j
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, shifted, Sum.elim_inl, q2, ← hx]; ring
    · simp [shifted]
  have up : ‖vec (Sum.elim (fun i => M (s₀ + P.duration) κ i b) (0 : ρ ⊕ ε → ℂ))‖ ≤ 1 := by
    refine le_trans (le_of_eq ?_) col
    rw [norm_vec, norm_vec, Fintype.sum_sum_type]; simp
  rw [← hy, e]
  refine (norm_add_le _ _).trans (add_le_add k ?_)
  rw [norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) up).trans ((norm_ph_sub_le _ _).trans ?_)
  rwa [neg_sub_neg, abs_sub_comm]

end Pulse

/-! ## B. The atom -/

variable {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}

/-- **A flying atom with an excited state.** The mirror pulse and the splitting pulse are made of two beams each, with the same detuning `D` above the resonance. The first beam gives the atom the momentum `photon` on the way to the excited state, and the
second one takes it back so that the momentum of the ladder is left. -/
structure LightAtom (A : FlyingAtom) (r : ρ → ℤ) (m : ε → ℤ) where
  photon : Space3
  mirror : LightFields
  split : LightFields
  same : split.D = mirror.D
  rungs : Rungs r m
  mirror_eq : ∀ s, A.mirror.strength s = mirror.w₁ * mirror.w₂ * mirror.shape s ^ 2 / (2 * mirror.D)
  split_eq : ∀ s, A.split.strength s = split.w₁ * split.w₂ * split.shape s ^ 2 / (2 * split.D)

namespace LightAtom

variable {A : FlyingAtom} (ℓ : LightAtom A r m)

/-- The energies of the excited states over `ħ`, in the frame that turns with the light: the kinetic energy with the momentum of the photon, less the detuning. -/
noncomputable def up (e : ε) (κ : Space3) : ℝ := A.c * ‖κ + A.p + (m e : ℝ) • (A.p' - A.p) + ℓ.photon‖ ^ 2 - m e * A.freq - ℓ.mirror.D

lemma continuous_up (e : ε) : Continuous (ℓ.up e) := by unfold up; fun_prop

/-- The change of the detuning with the motion of the atom and its recoil. -/
lemma up_eq (e : ε) (κ : Space3) : ℓ.up e κ = A.energy 0 κ - m e * A.detuning κ + m e * (m e - 1) * A.recoil + A.c * (2 * ⟪κ + A.p + (m e : ℝ) • (A.p' - A.p), ℓ.photon⟫_ℝ + ‖ℓ.photon‖ ^ 2) - ℓ.mirror.D := by
  have h := A.rungEnergy_eq (fun _ : Unit => m e) (.inr ()) κ
  have e1 : Scattering.rungs (fun _ : Unit => m e) (.inr ()) = m e := rfl
  rw [FlyingAtom.rungEnergy, FlyingAtom.rungSite, e1] at h
  rw [up, norm_add_sq_real (κ + A.p + _) ℓ.photon, ← h, ← add_assoc]
  ring

/-- **What the bounds need of the beams**, for momenta in `D₁`: relative strengths of at most `B`, couplings of at most `w` with slopes of at most `w'`, a Doppler shift and recoil of the light of at most `V`, and light shifts that are the
same at all places up to `Y`. `gM` and `gS` are the strengths of the pulses for the common light shift. -/
structure Beams (D₁ : Set Space3) (B w w' V Y gM gS : ℝ) : Prop where
  mirror_le : ∀ κ, A.mirrorBeam.strength κ ≤ B
  split_le : ∀ κ, A.splitBeam.strength κ ≤ B
  mirror_field : ∀ s ∈ Icc 0 A.mirror.duration, (ℓ.mirror.w₁ + ℓ.mirror.w₂) / 2 * |ℓ.mirror.shape s| * √B ≤ w
  mirror_slope : ∀ s ∈ Icc 0 A.mirror.duration, (ℓ.mirror.w₁ + ℓ.mirror.w₂) / 2 * |ℓ.mirror.slope s| * √B ≤ w'
  split_field : ∀ s ∈ Icc 0 A.split.duration, (ℓ.split.w₁ + ℓ.split.w₂) / 2 * |ℓ.split.shape s| * √B ≤ w
  split_slope : ∀ s ∈ Icc 0 A.split.duration, (ℓ.split.w₁ + ℓ.split.w₂) / 2 * |ℓ.split.slope s| * √B ≤ w'
  doppler_nonneg : 0 ≤ V
  doppler : ∀ κ ∈ D₁, ∀ e, -2 ≤ m e → m e ≤ 2 → |A.c * (2 * ⟪κ + A.p + (m e : ℝ) • (A.p' - A.p), ℓ.photon⟫_ℝ + ‖ℓ.photon‖ ^ 2)| ≤ V
  shift_nonneg : 0 ≤ Y
  mirror_shift : ∀ κ ∈ D₁, ∀ a, |ℓ.mirror.lightShift 0 A.mirror.duration (A.mirrorBeam.strength (κ + A.site a)) - ℓ.mirror.lightShift 0 A.mirror.duration gM| ≤ Y
  split_shift : ∀ κ ∈ D₁, ∀ c : Fin 2 × Fin 2, |ℓ.split.lightShift 0 A.split.duration (A.splitBeam.strength (κ + (1 / 2 : ℝ) • (A.site c.1 + A.site c.2))) - ℓ.split.lightShift 0 A.split.duration gS| ≤ Y

/-- The same for an atom whose Doppler shift in the pulse is at most the recoil frequency. -/
structure Careful (D₁ : Set Space3) (B w w' V Y gM gS : ℝ) : Prop extends ℓ.Beams D₁ B w w' V Y gM gS where
  recoil_pos : 0 < A.recoil
  window : ∀ κ ∈ D₁, |A.detuning κ| ≤ A.recoil

/-- **How far the two pulses of an atom are off**, as a part of the amplitude: twice for the mirror pulse, and four times for the splitting pulse. -/
noncomputable def off (w w' V Y : ℝ) : ℝ := 2 * (lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil A.mirror.duration + Y) + 4 * (lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil A.split.duration + Y)

/-- The light shift doesn't depend on when the pulse starts. -/
lemma _root_.PhyslibColdAtoms.Scattering.LightFields.lightShift_start (F : LightFields) (s₀ T g : ℝ) : F.lightShift s₀ (s₀ + T) g = F.lightShift 0 T g := by
  rw [LightFields.lightShift, LightFields.lightShift]
  congr 1
  have h := intervalIntegral.integral_comp_sub_right (a := s₀) (b := s₀ + T) (fun x => F.shape x ^ 2) s₀
  simpa using h

namespace Beams

variable {ℓ} [Fintype ρ] [Fintype ε] {D₁ : Set Space3} {B w w' V Y gM gS : ℝ} (c : ℓ.Beams D₁ B w w' V Y gM gS)
include c

omit c in
lemma oneAtom {F : LightFields} {φ T s₀ : ℝ} {g : Space3 → ℝ} (cg : Continuous g) (hg : ∀ v, g v ≤ B) :
    ∃ M, (lightLasers F φ 0 (A.rungEnergy r) ℓ.up r m T s₀ fun v => √(g v)).OneAtom M (max 1 B) := by
  obtain ⟨M, M0, q⟩ := lightLasers_regular (T := T) (s₀ := s₀) (h := fun v => √(g v)) F φ 0 ℓ.rungs (A.continuous_rungEnergy r) ℓ.continuous_up cg.sqrt (H := max 1 B) fun v => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨le_max_of_le_left zero_le_one, ((hg v).trans (le_max_right 1 B)).trans ?_⟩
    nlinarith [le_max_left 1 B]
  exact ⟨M, ⟨q, M0, lightLasers_hermitian F φ 0, switched_light F φ 0⟩, le_max_of_le_left zero_le_one, lightLasers_diagonal F φ 0⟩

/-- **The lasers of the atom**, with all its states: the two of an ideal pulse, the other rungs and the excited states. -/
noncomputable def lasers : AtomLasers A (ρ ⊕ ε) Unit (max 1 B) where
  energy := allEnergies (A.rungEnergy r) ℓ.up
  continuous_energy i := by
    rcases i with a | q | e
    exacts [A.continuous_rungEnergy r _, A.continuous_rungEnergy r _, ℓ.continuous_up e]
  energy_two := A.rungEnergy_inl r
  mirror _ := lightLasers ℓ.mirror A.χ 0 (A.rungEnergy r) ℓ.up r m A.mirror.duration 0 fun v => √(A.mirrorProfile v)
  split _ φ := lightLasers ℓ.split (φ + A.freq * A.delay) 0 (A.rungEnergy r) ℓ.up r m A.split.duration (A.mirror.duration + A.delay) fun v => √(A.splitProfile v)
  mirror_energy _ := rfl
  split_energy _ _ := rfl
  one _ φ := by
    obtain ⟨M₁, h₁⟩ := Beams.oneAtom (ℓ := ℓ) (F := ℓ.mirror) (φ := A.χ) (T := A.mirror.duration) (s₀ := 0) A.continuous_mirrorProfile fun v => c.mirror_le _
    obtain ⟨M₂, h₂⟩ := Beams.oneAtom (ℓ := ℓ) (F := ℓ.split) (φ := φ + A.freq * A.delay) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) A.continuous_splitProfile fun v => c.split_le _
    exact ⟨max M₁ M₂, ⟨⟨h₁.regular.mono (le_max_left _ _) le_rfl, h₁.nonneg.trans (le_max_left _ _), h₁.hermitian, h₁.switched⟩, h₁.bound, h₁.diag⟩,
      ⟨⟨h₂.regular.mono (le_max_right _ _) le_rfl, h₂.nonneg.trans (le_max_right _ _), h₂.hermitian, h₂.switched⟩, h₂.bound, h₂.diag⟩⟩
  turn _ _ := ph (-ℓ.mirror.lightShift 0 A.mirror.duration gM) * ph (-ℓ.split.lightShift 0 A.split.duration gS)
  norm_turn _ _ := by rw [norm_mul, norm_ph, norm_ph, one_mul]

end Beams

namespace Careful

variable {ℓ} {D₁ : Set Space3} {B w w' V Y gM gS : ℝ} (c : ℓ.Careful D₁ B w w' V Y gM gS)
include c

lemma gap {κ : Space3} (hκ : κ ∈ D₁) (j : ρ) (b : Fin 2) (h : r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1) : A.recoil ≤ |A.rungEnergy r (.inr j) κ - A.rungEnergy r (.inl b) κ| := by
  refine A.recoil_le_gap r (ℓ.rungs.other j) (c.window κ hκ) 0 b ?_
  change hop 0 (r j) (![0, 1] b) ≠ 0
  unfold hop
  rcases h with h | h
  · rw [ite_eq_left h, ph_zero]; exact one_ne_zero
  · rw [ite_eq_right (by omega), ite_eq_left h, neg_zero, ph_zero]; exact one_ne_zero

lemma drift {κ : Space3} (hκ : κ ∈ D₁) (e : ε) (i : Fin 2 ⊕ ρ) (n : ℤ) (hi : Scattering.rungs r i = n) (h1 : -1 ≤ n) (h2 : n ≤ 2) (h : n = m e ∨ n = m e + 1) :
    |ℓ.up e κ - A.rungEnergy r i κ + ℓ.mirror.D| ≤ V + 5 * A.recoil := by
  have R0 := c.recoil_pos
  have Δ := abs_le.1 (c.window κ hκ)
  have d := abs_le.1 (c.doppler κ hκ e (by omega) (by omega))
  rw [ℓ.up_eq, A.rungEnergy_eq, hi, abs_le]
  rcases h with rfl | rfl
  · constructor <;> linarith
  · have m1 : (-2 : ℝ) ≤ m e := by exact_mod_cast (show -2 ≤ m e by omega)
    have m2 : (m e : ℝ) ≤ 1 := by exact_mod_cast (show m e ≤ 1 by omega)
    push_cast
    have e1 := mul_le_mul_of_nonneg_right m1 R0.le
    have e2 := mul_le_mul_of_nonneg_right m2 R0.le
    constructor <;> nlinarith

variable [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε]

/-- **The mirror pulse is near ideal.** -/
theorem near_mirror {σ : ℝ} (h : A.mirror.duration ≤ σ) (a : Fin 2) :
    NearIdeal (lightLasers ℓ.mirror A.χ 0 (A.rungEnergy r) ℓ.up r m A.mirror.duration 0 fun v => √(A.mirrorProfile v)) (A.mirrorTurn a) (A.velocity a) 0 σ D₁ a (ph (-ℓ.mirror.lightShift 0 A.mirror.duration gM))
      (lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil A.mirror.duration + Y) := by
  have k := light_nearIdeal (E := A.rungEnergy r) (E' := ℓ.up) (g := A.mirrorProfile) (u := A.velocity a) (φ := A.χ) (s₀ := 0) (σ₀ := 0) (σ₁ := σ) (D₁ := D₁) (g₀ := gM) (Y := Y) ℓ.rungs (A.continuous_rungEnergy r) ℓ.continuous_up
    A.continuous_mirrorProfile A.mirrorProfile_nonneg (fun v => c.mirror_le _) ℓ.mirror_eq (A.continuous_velocity a) le_rfl (by rwa [zero_add]) c.mirror_field c.mirror_slope c.recoil_pos (fun κ hκ => c.gap hκ)
    (by linarith [c.doppler_nonneg, c.recoil_pos]) (fun κ hκ => c.drift hκ) (fun κ hκ => by rw [zero_add, FlyingAtom.mirrorProfile, A.place_self]; exact c.mirror_shift κ hκ a) a
  have e : (fun a => A.rungEnergy r (.inl a)) = A.energy := funext fun a => A.rungEnergy_inl r a
  simp only [e, zero_add] at k
  exact k

/-- **The splitting pulse is near ideal.** -/
theorem near_split {ρ₀ ρ' : ℝ} (h0 : ρ₀ ≤ A.mirror.duration + A.delay) (h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ') (φ : ℝ) (d : Fin 2 × Fin 2) :
    NearIdeal (lightLasers ℓ.split (φ + A.freq * A.delay) 0 (A.rungEnergy r) ℓ.up r m A.split.duration (A.mirror.duration + A.delay) fun v => √(A.splitProfile v)) (A.splitTurn φ d)
      (fun κ => (1 / 2 : ℝ) • (A.velocity d.1 κ + A.velocity d.2 κ)) ρ₀ ρ' D₁ d.2 (ph (-ℓ.split.lightShift 0 A.split.duration gS)) (lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil A.split.duration + Y) := by
  have k := light_nearIdeal (E := A.rungEnergy r) (E' := ℓ.up) (g := A.splitProfile) (u := fun κ => (1 / 2 : ℝ) • (A.velocity d.1 κ + A.velocity d.2 κ)) (φ := φ + A.freq * A.delay) (s₀ := A.mirror.duration + A.delay) (σ₀ := ρ₀) (σ₁ := ρ')
    (D₁ := D₁) (g₀ := gS) (Y := Y) ℓ.rungs (A.continuous_rungEnergy r) ℓ.continuous_up A.continuous_splitProfile A.splitProfile_nonneg (fun v => c.split_le _) ℓ.split_eq
    (((A.continuous_velocity d.1).add (A.continuous_velocity d.2)).const_smul (1 / 2 : ℝ)) h0 h1 c.split_field c.split_slope c.recoil_pos (fun κ hκ => c.gap hκ)
    (show 0 ≤ V + 5 * A.recoil by linarith [c.doppler_nonneg, c.recoil_pos]) (fun κ hκ => by rw [ℓ.same]; exact c.drift hκ)
    (fun κ hκ => by rw [LightFields.lightShift_start, LightFields.lightShift_start, FlyingAtom.splitProfile, A.place_eq]; exact c.split_shift κ hκ d) d.2
  have e : (fun a => A.rungEnergy r (.inl a)) = A.energy := funext fun a => A.rungEnergy_inl r a
  rw [LightFields.lightShift_start, ℓ.same] at k
  simp only [e] at k
  exact k

omit [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε] in
lemma bound_nonneg : 0 ≤ B := (A.mirrorBeam.nonneg 0).trans (c.mirror_le 0)

omit [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε] in
lemma w_nonneg : 0 ≤ w :=
  le_trans (by have := ℓ.mirror.w₁_nonneg; have := ℓ.mirror.w₂_nonneg; positivity) (c.mirror_field 0 ⟨le_rfl, A.mirror.duration_nonneg⟩)

omit [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε] in
lemma w'_nonneg : 0 ≤ w' :=
  le_trans (by have := ℓ.mirror.w₁_nonneg; have := ℓ.mirror.w₂_nonneg; positivity) (c.mirror_slope 0 ⟨le_rfl, A.mirror.duration_nonneg⟩)

omit [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε] in
lemma lightOff_nonneg {T : ℝ} (T0 : 0 ≤ T) : 0 ≤ lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil T := by
  have := c.w_nonneg; have := c.w'_nonneg; have := ℓ.mirror.D_pos; have := c.recoil_pos; have := c.doppler_nonneg
  unfold lightOff lightSpill; positivity

omit [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε] in
lemma off_nonneg : 0 ≤ ℓ.off w w' V Y := by
  have := c.lightOff_nonneg A.mirror.duration_nonneg; have := c.lightOff_nonneg A.split.duration_nonneg; have := c.shift_nonneg
  unfold off; positivity

end Careful

/-! ## C. The pair -/

section Pair

variable {A₁ A₂ : FlyingAtom} {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁] [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → ℤ} {m₂ : ε₂ → ℤ}
  {ℓ₁ : LightAtom A₁ r₁ m₁} {ℓ₂ : LightAtom A₂ r₂ m₂} {D₁ D₂ : Set Space3} {B w₁ w₁' V₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ Y₂ gM₂ gS₂ σ ρ₀ ρ' : ℝ}

/-- **The lasers of a pair of atoms with excited states are near ideal**: after both pulses the amplitudes are off by at most the sum of `LightAtom.off` for the two atoms. -/
theorem near (c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ Y₁ gM₁ gS₁) (c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ Y₂ gM₂ gS₂) (I : InTime A₁ A₂ B σ ρ₀ ρ') {D : Set (Both Space3 Space3)} (hD : ∀ κ ∈ D, κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) :
    c₁.toBeams.lasers.Near c₂.toBeams.lasers D σ ρ₀ ρ' (ℓ₁.off w₁ w₁' V₁ Y₁ + ℓ₂.off w₂ w₂' V₂ Y₂) := by
  intro t ht φ₁ φ₂ x hx a₂ b₂ h start ε hε
  have I' : InTime A₁ A₂ (max 1 B) σ ρ₀ ρ' := ⟨I.ne₁, I.ne₂, fun κ => ⟨(I.beam κ).1.trans (le_max_right _ _), (I.beam κ).2.1.trans (le_max_right _ _), (I.beam κ).2.2.1.trans (le_max_right _ _), (I.beam κ).2.2.2.trans (le_max_right _ _)⟩,
    I.mirror₁, I.mirror₂, I.before₁, I.before₂, I.after₁, I.after₂⟩
  obtain ⟨M₁, p₁, q₁⟩ := c₁.toBeams.lasers.one () φ₁
  obtain ⟨M₂, p₂, q₂⟩ := c₂.toBeams.lasers.one () φ₂
  have n₁ := add_nonneg (c₁.lightOff_nonneg A₁.mirror.duration_nonneg) c₁.shift_nonneg
  have n₂ := add_nonneg (c₂.lightOff_nonneg A₂.mirror.duration_nonneg) c₂.shift_nonneg
  have s₁ := add_nonneg (c₁.lightOff_nonneg A₁.split.duration_nonneg) c₁.shift_nonneg
  have s₂ := add_nonneg (c₂.lightOff_nonneg A₂.split.duration_nonneg) c₂.shift_nonneg
  have k := two_pulses_close I' p₁ q₁ p₂ q₂ (A₁.rungEnergy_inl r₁) (A₂.rungEnergy_inl r₂) (norm_ph _) (norm_ph _) (norm_ph _) (add_nonneg n₁ n₂) (add_nonneg s₁ s₂) (c₁.near_mirror I.mirror₁) (c₂.near_mirror I.mirror₂)
    (c₁.near_split I.before₁ I.after₁ φ₁) (c₂.near_split I.before₂ I.after₂ φ₂) ht (fun i => by filter_upwards [hx i] with κ h hκ using h fun h' => hκ (hD κ h')) h start hε
  filter_upwards [k] with n hn d₁ d₂ a b hab h0
  have k2 := hn hab h0
  have e : c₁.toBeams.lasers.turn d₁ φ₁ * c₂.toBeams.lasers.turn d₂ φ₂ = ph (-ℓ₁.mirror.lightShift 0 A₁.mirror.duration gM₁) * ph (-ℓ₂.mirror.lightShift 0 A₂.mirror.duration gM₂) *
      (ph (-ℓ₁.split.lightShift 0 A₁.split.duration gS₁) * ph (-ℓ₂.split.lightShift 0 A₂.split.duration gS₂)) := by
    simp only [Beams.lasers]; ring
  rw [e]
  refine k2.trans (le_of_eq ?_)
  rw [off, off]; ring

end Pair

end LightAtom

end PhyslibColdAtoms.Scattering
