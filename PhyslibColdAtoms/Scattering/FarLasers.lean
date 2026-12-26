/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FarCouplings
import PhyslibColdAtoms.Scattering.PathBounds
import PhyslibColdAtoms.Scattering.LightPulse

/-!
# Lasers with a part that turns against the atom

## Overview

The two beams of a pulse couple an atom to its excited state in two ways. One is near the resonance, and the other one is off by the sum of the frequencies of the light and of the atom. This file adds such couplings to any lasers and shows that they change
little.

## Key results

* `Lasers.withFar` : lasers with further couplings that are on during a pulse.
* `Lasers.Turns.withFar_close` : **an atom at a known place ends almost as without these couplings**, up to `farOff`.
* `NearIdeal.withFar` : lasers that are near ideal stay near ideal.

## Hypotheses

Those of `FarCouplings`: the energies of the states that the further couplings join differ by at least `G`, for all momenta of interest.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology ComplexConjugate InnerProductSpace

variable {ι S : Type*}

/-- **Lasers with further couplings** `C`, which are on from the time `s₀` for the time `T`, with the strength `p` in time and the profile `h`. -/
noncomputable def Lasers.withFar (L : Lasers ι S) (C : ι → ι → ℂ) (p : ℝ → ℝ) (s₀ T : ℝ) (h : S → ℝ) : Lasers ι S := by
  classical
  exact {
    energy := L.energy
    strength := fun i j s => if C i j = 0 then L.strength i j s else C i j * ((if s ∈ Ico s₀ (s₀ + T) then p (s - s₀) else 0 : ℝ) : ℂ)
    profile := fun i j v => if C i j = 0 then L.profile i j v else (h v : ℂ) }

/-- Couplings between other pairs of states than those that the lasers `L` join. -/
structure Lasers.Apart (L : Lasers ι S) (C : ι → ι → ℂ) : Prop where
  symm : ∀ i j, conj (C i j) = C j i
  diag : ∀ i, C i i = 0
  apart : ∀ i j, C i j ≠ 0 → ∀ s, L.strength i j s = 0

variable {L : Lasers ι S} {C : ι → ι → ℂ} {p : ℝ → ℝ} {s₀ T : ℝ} {h : S → ℝ}

lemma Lasers.Apart.eq_zero (H : L.Apart C) {i j : ι} : C i j = 0 ↔ C j i = 0 := by
  rw [← H.symm i j, map_eq_zero]

/-- The couplings of `L` and the further ones act on different pairs of states. -/
lemma Lasers.Apart.apply (H : L.Apart C) (i j : ι) (s : ℝ) (v : S) : (L.withFar C p s₀ T h).strength i j s * (L.withFar C p s₀ T h).profile i j v =
    L.strength i j s * L.profile i j v + C i j * ((if s ∈ Ico s₀ (s₀ + T) then p (s - s₀) else 0 : ℝ) : ℂ) * h v := by
  classical
  by_cases c : C i j = 0
  · simp [Lasers.withFar, c]
  · simp [Lasers.withFar, c, H.apart i j c s]

lemma Lasers.Apart.switched (hL : Lasers.Switched fun s i j => L.strength i j s) (cp : Continuous p) : Lasers.Switched fun s i j => (L.withFar C p s₀ T h).strength i j s := by
  classical
  refine ((Lasers.switched_cut (p := fun s => p (s - s₀)) (cp.comp (by fun_prop)) s₀ (s₀ + T)).prodMk hL).map (u := fun x : ℝ × (ι → ι → ℂ) => fun i j => if C i j = 0 then x.2 i j else C i j * (x.1 : ℂ)) ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  split_ifs <;> fun_prop

/-- The profiles are uniformly continuous when those of `L` and `h` are. -/
lemma uniform_withFar [UniformSpace S] (p : ℝ → ℝ) (s₀ T : ℝ) (hL : ∀ i j, UniformContinuous (L.profile i j)) (uh : UniformContinuous h) (i j : ι) : UniformContinuous ((L.withFar C p s₀ T h).profile i j) := by
  classical
  by_cases c : C i j = 0
  · simpa only [Lasers.withFar, c, ite_true] using hL i j
  · simp only [Lasers.withFar, c, ite_false]; exact Complex.isometry_ofReal.uniformContinuous.comp uh

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι]

/-- **These are proper lasers.** -/
lemma Lasers.Apart.oneAtom (H : L.Apart C) {A B : ℝ} (hL : L.OneAtom A B) (cp : Continuous p) (ch : Continuous h) (hh : ∀ v, |h v| ≤ B) : ∃ A', (L.withFar C p s₀ T h).OneAtom A' B := by
  classical
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn (cp.continuousOn (s := Icc 0 T))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i, ∑ j, ‖C i j‖ := ⟨_, rfl⟩
  have q1 : ∀ i j, ‖C i j‖ ≤ Q := fun i j => by
    rw [hQ]
    exact (Finset.single_le_sum (f := fun j => ‖C i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖C i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have Q0 : 0 ≤ Q := by rw [hQ]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨A + Q * |P|, ⟨⟨hL.regular.energy, fun i j => ?_, fun i j s => ?_, fun i j v => ?_⟩, add_nonneg hL.nonneg (by positivity), fun i j s v => ?_, Lasers.Apart.switched hL.switched cp⟩, hL.bound, fun i s => ?_⟩
  · by_cases c : C i j = 0
    · simpa only [Lasers.withFar, c, ite_true] using hL.regular.profile i j
    · simp only [Lasers.withFar, c, ite_false]; exact Complex.continuous_ofReal.comp ch
  · by_cases c : C i j = 0
    · simp only [Lasers.withFar, c, ite_true]
      linarith [hL.regular.strength_le i j s, mul_nonneg Q0 (abs_nonneg P)]
    · simp only [Lasers.withFar, c, ite_false]
      rw [norm_mul]
      have k : ‖((if s ∈ Ico s₀ (s₀ + T) then p (s - s₀) else 0 : ℝ) : ℂ)‖ ≤ |P| := by
        rw [Complex.norm_real]
        split_ifs with hs
        · exact (hP (s - s₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (le_abs_self P)
        · simp
      linarith [mul_le_mul (q1 i j) k (norm_nonneg _) Q0, hL.nonneg]
  · by_cases c : C i j = 0
    · simpa only [Lasers.withFar, c, ite_true] using hL.regular.profile_le i j v
    · simp only [Lasers.withFar, c, ite_false, Complex.norm_real]; exact hh v
  · rw [H.apply, H.apply, map_add, hL.hermitian]
    simp only [map_mul, H.symm, Complex.conj_ofReal]
  · simpa only [Lasers.withFar, H.diag, ite_true] using hL.diag i s

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
/-- Two atoms in the same lasers don't come apart. -/
lemma norm_sub_le_of_turnRate [DecidableEq ι] (hH : L.Hermitian) {u : S → S} {κ : S} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → EuclideanSpace ℂ ι} (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (df : ∀ s ∈ Ico a b, HasDerivWithinAt f (L.turnRate u s κ (f s)) (Ici s) s) (dg : ∀ s ∈ Ico a b, HasDerivWithinAt g (L.turnRate u s κ (g s)) (Ici s) s) : ‖f b - g b‖ ≤ ‖f a - g a‖ := by
  have sub : ∀ (s : ℝ) (x y : EuclideanSpace ℂ ι), L.turnRate u s κ (x - y) = L.turnRate u s κ x - L.turnRate u s κ y := fun s x y => by
    ext j; simp [Lasers.turnRate, mul_sub, Finset.sum_sub_distrib]
  have k := norm_le_of_turn_add (f := fun s => f s - g s) (p := fun s => L.turnRate u s κ (f s - g s)) (e := fun _ => 0) (c := 0) hab (cf.sub cg) le_rfl
    (fun s hs => by rw [add_zero, sub]; exact (df s hs).sub (dg s hs)) (fun s _ => Lasers.re_inner_turnRate hH u s κ _) fun _ _ => by simp
  rwa [mul_zero, add_zero] at k

variable [DecidableEq ι]

/-- **An atom at a known place ends almost as without the further couplings.** `w₀` bounds the sum of the couplings of each state, `b` and `b'` the couplings and their slopes in the pulse, `G` the differences of the energies of the states that they join, and `a` how fast the lasers `L` change the state
during the pulse. -/
theorem Lasers.Turns.withFar_close (H : L.Apart C) {A B : ℝ} (hL : L.OneAtom A B) {p' : ℝ → ℝ} (dp : ∀ s, HasDerivAt p (p' s) s) (ch : Continuous h) (hh : ∀ v, |h v| ≤ B) {u : S → S} (mu : Measurable u) {σ₀ σ₁ : ℝ} (T0 : 0 ≤ T) (h0 : σ₀ ≤ s₀)
    (h1 : s₀ + T ≤ σ₁) {D₁ : Set S} {w₀ a b b' G : ℝ} (w0 : 0 ≤ w₀) (row : ∀ i, ∑ j, ‖C i j‖ ≤ w₀) (a0 : 0 ≤ a) (hG : 0 < G) (field : ∀ s ∈ Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p s| * |h (u κ)|) ≤ b)
    (slope : ∀ s ∈ Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p' s| * |h (u κ)|) ≤ b') (gap : ∀ κ ∈ D₁, ∀ i j, C i j ≠ 0 → G ≤ |L.energy i κ - L.energy j κ|) (rate : ∀ s ∈ Ico s₀ (s₀ + T), ∀ κ ∈ D₁, ∀ x, ‖L.turnRate u s κ x‖ ≤ a * ‖x‖)
    {W : ℝ → S → Matrix ι ι ℂ} (hW : L.Turns u σ₀ σ₁ W) (W0 : ∀ κ, W σ₀ κ = 1) :
    ∃ W', (L.withFar C p s₀ T h).Turns u σ₀ σ₁ W' ∧ (∀ κ, W' σ₀ κ = 1) ∧ ∀ κ ∈ D₁, ∀ i, ‖Lasers.amplitudes W' κ i σ₁ - Lasers.amplitudes W κ i σ₁‖ ≤ farOff a b b' G T := by
  have cp : Continuous p := continuous_iff_continuousAt.2 fun s => (dp s).continuousAt
  obtain ⟨A', hL'⟩ := H.oneAtom (p := p) (s₀ := s₀) (T := T) hL cp ch hh
  have s01 : s₀ ≤ s₀ + T := by linarith
  have sw : ∀ i j, Lasers.Switched ((L.withFar C p s₀ T h).strength i j) := fun i j => hL'.switched.map (u := fun x : ι → ι → ℂ => x i j) (by fun_prop)
  obtain ⟨W', tW', W0'⟩ := Lasers.exists_turns hL'.regular hL'.nonneg (fun i j => (sw i j).measurable) (fun i j s => (sw i j).right s) mu (h0.trans (s01.trans h1))
  refine ⟨W', tW', W0', fun κ hκ i => ?_⟩
  -- the rates
  have off : ∀ s, s ∉ Ico s₀ (s₀ + T) → ∀ x, (L.withFar C p s₀ T h).turnRate u s κ x = L.turnRate u s κ x := fun s hs x => by
    ext i
    simp only [Lasers.turnRate, Lasers.rate]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_assoc, H.apply, ite_eq_right hs]
    simp [Lasers.withFar]
  have c1 := (tW'.continuousOn_amplitudes κ i)
  have c2 := (hW.continuousOn_amplitudes κ i)
  have d1 : ∀ s, s ∉ Ico s₀ (s₀ + T) → s ∈ Ico σ₀ σ₁ → HasDerivWithinAt (Lasers.amplitudes W' κ i) (L.turnRate u s κ (Lasers.amplitudes W' κ i s)) (Ici s) s := fun s hs hs' => by
    rw [← off s hs]; exact tW'.hasDeriv_amplitudes κ i hs'
  -- before the pulse
  have before := norm_sub_le_of_turnRate hL.hermitian h0 (c1.mono (Icc_subset_Icc_right (s01.trans h1))) (c2.mono (Icc_subset_Icc_right (s01.trans h1))) (fun s hs => d1 s (fun h => by linarith [h.1, hs.2]) ⟨hs.1, hs.2.trans_le (s01.trans h1)⟩)
    fun s hs => hW.hasDeriv_amplitudes κ i ⟨hs.1, hs.2.trans_le (s01.trans h1)⟩
  have same : Lasers.amplitudes W' κ i s₀ = Lasers.amplitudes W κ i s₀ := by
    have e : Lasers.amplitudes W' κ i σ₀ = Lasers.amplitudes W κ i σ₀ := by simp only [Lasers.amplitudes, W0, W0']
    rw [e, sub_self, norm_zero] at before
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm before (norm_nonneg _)))
  -- after the pulse
  have after := norm_sub_le_of_turnRate hL.hermitian h1 (c1.mono (Icc_subset_Icc_left (h0.trans s01))) (c2.mono (Icc_subset_Icc_left (h0.trans s01))) (fun s hs => d1 s (fun h => by linarith [h.2, hs.1]) ⟨(h0.trans s01).trans hs.1, hs.2⟩)
    fun s hs => hW.hasDeriv_amplitudes κ i ⟨(h0.trans s01).trans hs.1, hs.2⟩
  refine after.trans ?_
  -- the pulse
  have inside : ∀ s ∈ Icc s₀ (s₀ + T), s - s₀ ∈ Icc 0 T := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨q, hq⟩ : ∃ q, q = h (u κ) := ⟨_, rfl⟩
  have b0 : 0 ≤ b := (by positivity : 0 ≤ w₀ * (|p 0| * |h (u κ)|)).trans (field 0 ⟨le_rfl, T0⟩ κ hκ)
  have b0' : 0 ≤ b' := (by positivity : 0 ≤ w₀ * (|p' 0| * |h (u κ)|)).trans (slope 0 ⟨le_rfl, T0⟩ κ hκ)
  have col : ∀ j, ∑ i, ‖C i j‖ ≤ w₀ := fun j => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (row j)
    rw [← H.symm i j, RCLike.norm_conj]
  have bandOf : ∀ (y : ℝ) {z : ℝ}, 0 ≤ z → w₀ * (|y| * |q|) ≤ z → Band (fun i j => C i j * ((y * q : ℝ) : ℂ)) z := fun y z z0 hz => by
    have e : ∀ i j, ‖C i j * ((y * q : ℝ) : ℂ)‖ = ‖C i j‖ * (|y| * |q|) := fun i j => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine band_of_sums z0 (fun i => ?_) fun j => ?_
    · simp only [e]; rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right (row i) (by positivity)).trans hz
    · simp only [e]; rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right (col j) (by positivity)).trans hz
  have ne : ∀ {i j : ι} {y : ℂ}, C i j * y ≠ 0 → C i j ≠ 0 := fun h => left_ne_zero_of_mul h
  have key := far_couplings (E := fun i => L.energy i κ) (c := fun s i j => C i j * ((p (s - s₀) * q : ℝ) : ℂ)) (c' := fun s i j => C i j * ((p' (s - s₀) * q : ℝ) : ℂ)) (K := fun s => L.rate u s κ) (a := a) (b := b) (b' := b') (G := G) s01 hG b0 b0' a0
    (fun s i j => by
      have k := (dp (s - s₀)).comp s ((hasDerivAt_id s).sub_const s₀)
      rw [mul_one] at k
      exact ((k.mul_const q).ofReal_comp).const_mul _)
    (fun s hs => bandOf _ b0 (by rw [hq]; exact field _ (inside s hs) κ hκ)) (fun s hs => bandOf _ b0' (by rw [hq]; exact slope _ (inside s hs) κ hκ)) (fun s i j c => gap κ hκ i j (ne c)) (fun s i j c => gap κ hκ i j (ne c))
    (fun s i j => by rw [map_mul, H.symm, Complex.conj_ofReal]) (fun s i j => by
      have k := hL.hermitian i j s (u κ)
      rw [Lasers.rate, Lasers.rate, ← mul_assoc, map_mul, k, conj_ph, ← mul_assoc]; congr 2; ring)
    (fun s hs x => rate s hs κ hκ (vec x)) (f := fun s j => W' s κ j i) (g := fun s j => W s κ j i) (continuousOn_pi.2 fun j => (tW'.cont κ j i).mono (Icc_subset_Icc h0 h1)) (continuousOn_pi.2 fun j => (hW.cont κ j i).mono (Icc_subset_Icc h0 h1))
    (fun s hs => (hasDerivWithinAt_pi.2 fun j => tW'.deriv s ⟨h0.trans hs.1, hs.2.trans_le h1⟩ κ j i).congr_deriv ?_) (fun s hs => (hasDerivWithinAt_pi.2 fun j => hW.deriv s ⟨h0.trans hs.1, hs.2.trans_le h1⟩ κ j i))
    (congrArg (fun v : EuclideanSpace ℂ ι => (v : ι → ℂ)) same) fun s hs => hW.norm_amplitudes_le hL.hermitian (W0 κ) i ⟨h0.trans hs.1, hs.2.trans h1⟩
  · rw [add_sub_cancel_left] at key
    exact key
  · funext j
    rw [Pi.add_apply, through, through, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, H.apply, ite_eq_left hs, ← hq]
    simp only [Lasers.rate, phased, Lasers.withFar]
    push_cast; ring

/-- **Lasers that are near ideal stay near ideal** with couplings between states with very different energies. -/
theorem NearIdeal.withFar {ρ : Type} [Fintype ρ] [DecidableEq ρ] {L : Lasers (Fin 2 ⊕ ρ) Space3} {C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ} {h : Space3 → ℝ} (H : L.Apart C) {A B : ℝ} (hL : L.OneAtom A B) {p' : ℝ → ℝ} (dp : ∀ s, HasDerivAt p (p' s) s) (ch : Continuous h)
    (hh : ∀ v, |h v| ≤ B) {u : Space3 → Space3} (mu : Measurable u) {σ₀ σ₁ : ℝ} (T0 : 0 ≤ T) (h0 : σ₀ ≤ s₀) (h1 : s₀ + T ≤ σ₁) {D₁ : Set Space3} {w₀ a b b' G : ℝ} (w0 : 0 ≤ w₀) (row : ∀ i, ∑ j, ‖C i j‖ ≤ w₀) (a0 : 0 ≤ a) (hG : 0 < G)
    (field : ∀ s ∈ Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p s| * |h (u κ)|) ≤ b) (slope : ∀ s ∈ Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p' s| * |h (u κ)|) ≤ b') (gap : ∀ κ ∈ D₁, ∀ i j, C i j ≠ 0 → G ≤ |L.energy i κ - L.energy j κ|)
    (rate : ∀ s ∈ Ico s₀ (s₀ + T), ∀ κ ∈ D₁, ∀ x, ‖L.turnRate u s κ x‖ ≤ a * ‖x‖) {M : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ} {i : Fin 2} {γ : ℂ} {z : ℝ} (near : NearIdeal L M u σ₀ σ₁ D₁ i γ z) :
    NearIdeal (L.withFar C p s₀ T h) M u σ₀ σ₁ D₁ i γ (z + farOff a b b' G T) := by
  obtain ⟨W, tW, W0, hz⟩ := near
  obtain ⟨W', tW', W0', close⟩ := Lasers.Turns.withFar_close H hL dp ch hh mu T0 h0 h1 w0 row a0 hG field slope gap rate tW W0
  refine ⟨W', tW', W0', fun κ hκ => ?_⟩
  have e : (WithLp.toLp 2 fun j => W' σ₁ κ j (.inl i) - γ * Sum.elim (fun k => M σ₁ κ k i) 0 j : EuclideanSpace ℂ (Fin 2 ⊕ ρ)) =
      (WithLp.toLp 2 fun j => W σ₁ κ j (.inl i) - γ * Sum.elim (fun k => M σ₁ κ k i) 0 j) + (Lasers.amplitudes W' κ (.inl i) σ₁ - Lasers.amplitudes W κ (.inl i) σ₁) := by
    ext j
    simp only [Lasers.amplitudes, PiLp.add_apply, PiLp.sub_apply]; ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hz κ hκ) (close κ hκ _))

end PhyslibColdAtoms.Scattering
