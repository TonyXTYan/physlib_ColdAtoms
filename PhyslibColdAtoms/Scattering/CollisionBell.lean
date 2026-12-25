/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BranchLimits
import PhyslibColdAtoms.Scattering.MeasuredMomenta
import PhyslibColdAtoms.Scattering.TailAllWaves

/-!
# A Bell test on the atoms of a colliding wave packet

## Overview

Two atoms collide as a wave packet, with a hard core and the whole `1/r⁶` tail. Long after the collision, at the
time `t`, a mirror pulse exchanges the relative momenta `p + x` and `p' + x` with `|p| = |p'|`, and at
`2t` a `π/2` pulse on each atom mixes them. The offsets `x` lie in a selection `B` that the detectors
do not resolve. The correlation of the outcomes settles for `t → ∞` to that of the stationary amplitude `f`.
At low energy and for small selections `S` comes as close to `2√2` as one likes.

## Key results

* `tendsto_echoCHSH`, `echo_chsh`, `echo_chsh_small` : `S` settles for any wave whose momenta settle.
* `LongTail.norm_scatteredMomenta_sub_le` : the scattered atoms are spread nearly evenly over the directions if `f`
  hardly changes.
* `LongTail.collisionBranch` : the momentum amplitude in one selection, at the time of the last pulse.
* `LongTail.tendsto_collision_bellS` : **`S` settles**, for any selection that holds some of the atoms, and any
  four laser phases.
* `LongTail.collision_chsh` : the best value is `2√2 𝒱`, with the contrast `𝒱` of `outMomenta`.
* `LongTail.collision_chsh_small` : for small selections it is that of two directions of `scatteredMomenta`.
* `LongTail.chsh_scatteredMomenta_ge` : a bound for this from `|f - f₀| ≤ δ` on the packet.
* `SixTail.collision_chsh_near_max` : **a slow colliding packet gives `S > 2√2 - δ`**.

## Hypotheses

Those of `PacketParts` for the potential and the packet. The packet has no amplitude at `p` and `p'`
themselves. The selection holds some of the atoms: its weight in `outMomenta` is not zero. The pulses are
ideal, act long after the collision, and couple only `p + x` and `p' + x`. The two atoms get opposite momenta
from them, so the total momentum drops out if the wave is a product `g(P) φ(K)` (`visibility_total`); a wave in
which the total and the relative momentum are correlated is not covered. A real test needs two different
directions, and selections so small that they do not meet. `GaussianBell` allows atoms of the beam in the two directions. The low-energy
statement needs the conditions of `SixTail`, a scattering length that is finite and not zero, and a beam whose
amplitudes do not cancel in the sum over its directions.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology ComplexConjugate

lemma conj_energyPhase_mul (c t k : ℝ) : conj (energyPhase c t k) * energyPhase c t k = 1 := by
  rw [Complex.conj_mul', norm_energyPhase]; norm_num

lemma aestronglyMeasurable_energyPhase (c t : ℝ) (p : Space3) (ν : Measure Space3) :
    AEStronglyMeasurable (fun x : Space3 => energyPhase c t ‖p + x‖) ν :=
  ((continuous_energyPhase c t).comp (by fun_prop : Continuous fun x : Space3 => ‖p + x‖)).aestronglyMeasurable

lemma IsPacket.memLp_two {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) : MemLp φ 2 :=
  h.continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro (isCompact_shell k₁ k₂) h.range)

/-- The value for two directions, from the contrast. -/
lemma directionCHSH_eq {F : Direction → ℂ} {n n' : Direction} (h0 : F n ≠ 0 ∨ F n' ≠ 0) :
    directionCHSH F n n' = 2 * Real.sqrt 2 * visibility (Measure.dirac ()) (fun _ => F n) fun _ => F n' := by
  rw [directionCHSH, packet_chsh (memLp_const _) (memLp_const _)]
  simp only [branchWeight, integral_dirac]
  rcases h0 with h | h <;> · have := norm_pos_iff.2 h; positivity

/-- The momentum amplitudes `M` in the selection at `p`, after a mirror pulse that takes them to `p'` and the
same time of flight `t` again. -/
noncomputable def echoBranch (c t : ℝ) (M : Space3 → ℂ) (p p' x : Space3) : ℂ :=
  energyPhase c t ‖p' + x‖ * M (p + x)

section Echo

variable {c t : ℝ} {M : Space3 → ℂ} {ν : Measure Space3}

/-- With the phase of the first flight taken off, the second flight leaves the overlap and the weight as they are. -/
lemma echo_facts (M : Space3 → ℂ) (p p' : Space3) :
    branchOverlap ν (echoBranch c t M p p') (echoBranch c t M p' p) =
      branchOverlap ν (fun x => conj (energyPhase c t ‖p + x‖) * M (p + x))
        (fun x => conj (energyPhase c t ‖p' + x‖) * M (p' + x)) ∧
    branchWeight ν (echoBranch c t M p p') (echoBranch c t M p' p) =
      branchWeight ν (fun x => conj (energyPhase c t ‖p + x‖) * M (p + x))
        (fun x => conj (energyPhase c t ‖p' + x‖) * M (p' + x)) := by
  constructor
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [echoBranch, map_mul, Complex.conj_conj]
    ring
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [echoBranch, norm_mul, RCLike.norm_conj, norm_energyPhase]

end Echo

/-- **The CHSH value** of the pairs in the selections `p + B` and `p' + B` of a wave `Ψ`, after a mirror pulse and
the same time of flight again. -/
noncomputable def echoCHSH (c t : ℝ) (Ψ : Space3 → ℂ) (p p' : Space3) (B : Set Space3) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φA φB => packetCorr (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
    (echoBranch c t (momenta Ψ) p p') (echoBranch c t (momenta Ψ) p' p)) a₀ a₁ b₀ b₁

section Settle

variable {c : ℝ} {Ψ : ℝ → Space3 → ℂ} {θ : Space3 → ℂ} (mΨ : ∀ t, MemLp (Ψ t) 2) (mθ : MemLp θ 2)
  (hlim : Tendsto (fun t => ∫ K, ‖momenta (Ψ t) K - energyPhase c t ‖K‖ * θ K‖ ^ 2) atTop (𝓝 0))
include mΨ mθ hlim

/-- **`S` settles** for any wave whose momenta settle to `θ`, up to the phases of the free flight. -/
theorem tendsto_echoCHSH (p p' : Space3) (B : Set Space3)
    (h0 : 0 < branchWeight (volume.restrict B) (fun x => θ (p + x)) fun x => θ (p' + x)) (a₀ a₁ b₀ b₁ : ℝ) :
    Tendsto (fun t => echoCHSH c t (Ψ t) p p' B a₀ a₁ b₀ b₁) atTop
      (𝓝 (bellS (fun φA φB => packetCorr (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
        (fun x => θ (p + x)) fun x => θ (p' + x)) a₀ a₁ b₀ b₁)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ → Space3 → ℂ, ∀ t K, N t K =
      conj (energyPhase c t ‖K‖) * momenta (Ψ t) K := ⟨_, fun _ _ => rfl⟩
  have mM := fun t => memLp_momenta (mΨ t)
  have mN : ∀ t, MemLp (N t) 2 := fun t => by
    have cE : Continuous fun K : Space3 => conj (energyPhase c t ‖K‖) :=
      Complex.continuous_conj.comp ((continuous_energyPhase c t).comp continuous_norm)
    refine (mM t).congr_norm ?_ (ae_of_all _ fun K => ?_)
    · rw [funext (hN t)]
      exact cE.aestronglyMeasurable.mul (mM t).aestronglyMeasurable
    · rw [hN, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]
  have tN : Tendsto (fun t => ∫ K, ‖N t K - θ K‖ ^ 2) atTop (𝓝 0) := by
    refine hlim.congr fun t => integral_congr_ae (ae_of_all _ fun K => ?_)
    have e : N t K - θ K = conj (energyPhase c t ‖K‖) *
        (momenta (Ψ t) K - energyPhase c t ‖K‖ * θ K) := by
      rw [hN, mul_sub, ← mul_assoc, conj_energyPhase_mul, one_mul]
    dsimp only
    rw [e, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]
  -- one selection
  have sel : ∀ {f : Space3 → ℂ}, MemLp f 2 → ∀ q : Space3, MemLp (fun x => f (q + x)) 2 (volume.restrict B) :=
    fun {f} hf q => (hf.comp_measurePreserving (measurePreserving_add_left volume q)).restrict B
  have tsel : ∀ q : Space3, Tendsto (fun t => ∫ x in B, ‖N t (q + x) - θ (q + x)‖ ^ 2) atTop (𝓝 0) :=
    fun q => by
      refine squeeze_zero (fun t => integral_nonneg fun x => sq_nonneg _) (fun t => ?_) tN
      have i1 : Integrable fun K => ‖N t K - θ K‖ ^ 2 :=
        (memLp_two_iff_integrable_sq_norm ((mN t).sub mθ).aestronglyMeasurable).1 ((mN t).sub mθ)
      refine (setIntegral_le_integral (i1.comp_add_left q) (ae_of_all _ fun x => sq_nonneg _)).trans (le_of_eq ?_)
      exact integral_add_left_eq_self (fun K => ‖N t K - θ K‖ ^ 2) q
  have key := tendsto_bellS (fun t => sel (mN t) p) (fun t => sel (mN t) p') (sel mθ p) (sel mθ p') (tsel p) (tsel p')
    h0 a₀ a₁ b₀ b₁
  -- the second flight changes nothing
  refine key.congr' ?_
  have hw := (tendsto_overlap_weight (fun t => sel (mN t) p) (fun t => sel (mN t) p') (sel mθ p) (sel mθ p')
    (tsel p) (tsel p')).2
  filter_upwards [hw.eventually (lt_mem_nhds h0)] with t ht
  obtain ⟨e1, e2⟩ := echo_facts (c := c) (t := t) (ν := volume.restrict B) (momenta (Ψ t)) p p'
  have mE : ∀ q q' : Space3, MemLp (echoBranch c t (momenta (Ψ t)) q q') 2 (volume.restrict B) := fun q q' => by
    have m1 := sel (mM t) q
    refine m1.congr_norm ((aestronglyMeasurable_energyPhase c t q' _).mul m1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [echoBranch, norm_mul, norm_energyPhase, one_mul]
  have eN : ∀ q : Space3, (fun x => N t (q + x)) =
      fun x => conj (energyPhase c t ‖q + x‖) * momenta (Ψ t) (q + x) := fun q => funext fun x => hN t _
  have hw' : 0 < branchWeight (volume.restrict B) (echoBranch c t (momenta (Ψ t)) p p') (echoBranch c t (momenta (Ψ t)) p' p) := by
    rw [e2, ← eN, ← eN]; exact ht
  have e3 : ∀ φA φB, packetCorr (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
      (fun x => N t (p + x)) (fun x => N t (p' + x)) = packetCorr (volume.restrict B) (fun _ => splitter φA)
        (fun _ => splitter φB) (echoBranch c t (momenta (Ψ t)) p p') (echoBranch c t (momenta (Ψ t)) p' p) := fun φA φB => by
    rw [packetCorr_splitter_eq (sel (mN t) p) (sel (mN t) p') ht, packetCorr_splitter_eq (mE p p') (mE p' p) hw',
      e1, e2, ← eN, ← eN]
  rw [echoCHSH]
  simp only [e3]

/-- **The best value of `S`** is `2√2` times the contrast of `θ`. -/
theorem echo_chsh (p p' : Space3) (B : Set Space3) {α : ℝ}
    (hα : α = branchPhase (volume.restrict B) (fun x => θ (p + x)) fun x => θ (p' + x))
    (h0 : 0 < branchWeight (volume.restrict B) (fun x => θ (p + x)) fun x => θ (p' + x)) :
    Tendsto (fun t => echoCHSH c t (Ψ t) p p' B α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)) atTop
      (𝓝 (2 * Real.sqrt 2 * visibility (volume.restrict B) (fun x => θ (p + x)) fun x => θ (p' + x))) := by
  have sel : ∀ q : Space3, MemLp (fun x => θ (q + x)) 2 (volume.restrict B) := fun q =>
    (mθ.comp_measurePreserving (measurePreserving_add_left volume q)).restrict B
  rw [← packet_chsh (sel p) (sel p') h0, ← hα]
  exact tendsto_echoCHSH mΨ mθ hlim p p' B h0 _ _ _ _

/-- **Small selections** about two momenta near which `θ` is continuous: `S` comes as close as one likes to the
value of these two sharp momenta. -/
theorem echo_chsh_small {p p' : Space3} {θ' : Space3 → ℂ} (cθ : Continuous θ') {r : ℝ} (hr : 0 < r)
    (hp : ∀ x, ‖x‖ < r → θ (p + x) = θ' (p + x)) (hp' : ∀ x, ‖x‖ < r → θ (p' + x) = θ' (p' + x)) (hne : θ p ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop,
      2 * Real.sqrt 2 * visibility (Measure.dirac ()) (fun _ => θ p) (fun _ => θ p') - δ <
        echoCHSH c t (Ψ t) p p' (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have c1 : ∀ q : Space3, Continuous fun x => θ' (q + x) := fun q => cθ.comp (continuous_const.add continuous_id)
  have e1 : θ' (p + 0) = θ p := by rw [← hp 0 (by simpa using hr), add_zero]
  have e2 : θ' (p' + 0) = θ p' := by rw [← hp' 0 (by simpa using hr), add_zero]
  have hpos : 0 < ‖θ' (p + 0)‖ ^ 2 + ‖θ' (p' + 0)‖ ^ 2 := by
    rw [e1]
    have := norm_pos_iff.2 hne
    positivity
  have h1 := (tendsto_visibility_ball (c1 p) (c1 p') hpos).const_mul (2 * Real.sqrt 2)
  have h2 := eventually_weight_pos (c1 p) (c1 p') hpos
  rw [e1, e2] at h1
  obtain ⟨η₀, hη₀, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (((h1.eventually (lt_mem_nhds (sub_lt_self _ hδ))).and h2).and
    (Ioo_mem_nhdsGT hr))
  refine ⟨η₀, hη₀, fun η hη => ⟨branchPhase (volume.restrict (Metric.ball 0 η)) (fun x => θ (p + x)) fun x => θ (p' + x), ?_⟩⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := hs hη
  have hb : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space3) η)), θ (p + x) = θ' (p + x) ∧ θ (p' + x) = θ' (p' + x) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hx' : ‖x‖ < r := (mem_ball_zero_iff.1 hx).trans h6.2
    exact ⟨hp x hx', hp' x hx'⟩
  have ew : branchWeight (volume.restrict (Metric.ball (0 : Space3) η)) (fun x => θ (p + x)) (fun x => θ (p' + x)) =
      branchWeight (volume.restrict (Metric.ball (0 : Space3) η)) (fun x => θ' (p + x)) fun x => θ' (p' + x) := by
    refine integral_congr_ae ?_
    filter_upwards [hb] with x hx
    rw [hx.1, hx.2]
  have eo : branchOverlap (volume.restrict (Metric.ball (0 : Space3) η)) (fun x => θ (p + x)) (fun x => θ (p' + x)) =
      branchOverlap (volume.restrict (Metric.ball (0 : Space3) η)) (fun x => θ' (p + x)) fun x => θ' (p' + x) := by
    refine integral_congr_ae ?_
    filter_upwards [hb] with x hx
    rw [hx.1, hx.2]
  have ev : visibility (volume.restrict (Metric.ball (0 : Space3) η)) (fun x => θ (p + x)) (fun x => θ (p' + x)) =
      visibility (volume.restrict (Metric.ball (0 : Space3) η)) (fun x => θ' (p + x)) fun x => θ' (p' + x) := by
    rw [visibility, visibility, ew, eo]
  refine (echo_chsh mΨ mθ hlim p p' _ rfl (by rw [ew]; exact h5)).eventually (lt_mem_nhds ?_)
  rw [ev]
  exact h4

end Settle

namespace LongTail

/-- **The momentum amplitude in the selection at `p`** when the last pulse acts: the exact packet at the time
`t` after the collision, a mirror pulse to `p'`, and the same time again. -/
noncomputable def collisionBranch (L : LongTail) (φ : Space3 → ℂ) (c t : ℝ) (p p' : Space3) : Space3 → ℂ :=
  echoBranch c t (momenta (L.wholePacket φ c t)) p p'

/-- **The CHSH value** of the pairs in the selections `p + B` and `p' + B`, at the time `t`. -/
noncomputable def collisionCHSH (L : LongTail) (φ : Space3 → ℂ) (c t : ℝ) (p p' : Space3) (B : Set Space3)
    (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φA φB => packetCorr (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
    (L.collisionBranch φ c t p p') (L.collisionBranch φ c t p' p)) a₀ a₁ b₀ b₁

variable {L : LongTail} {φ : Space3 → ℂ} {c : ℝ} {D R k₁ k₂ : ℝ}
  (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (h : IsPacket k₁ k₂ φ)
include hR hD h

/-- **`S` settles after the collision**, for any selection with a weight that is not zero and any laser phases, to
the value of the amplitudes `outMomenta`: the beam and the scattered atoms with the stationary amplitude `f`. -/
theorem tendsto_collision_bellS (hc : 0 < c) (p p' : Space3) (B : Set Space3)
    (h0 : 0 < branchWeight (volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x))
    (a₀ a₁ b₀ b₁ : ℝ) :
    Tendsto (fun t => L.collisionCHSH φ c t p p' B a₀ a₁ b₀ b₁) atTop
      (𝓝 (bellS (fun φA φB => packetCorr (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
        (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)) a₀ a₁ b₀ b₁)) :=
  tendsto_echoCHSH (fun t => memLp_wholePacket hR hD h t) (isPacket_outMomenta hR hD h).memLp_two
    (tendsto_momenta hR hD h hc) p p' B h0 a₀ a₁ b₀ b₁

/-- **The best value of `S` after the collision** is `2√2` times the contrast of `outMomenta`. -/
theorem collision_chsh (hc : 0 < c) (p p' : Space3) (B : Set Space3) {α : ℝ}
    (hα : α = branchPhase (volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x))
    (h0 : 0 < branchWeight (volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)) :
    Tendsto (fun t => L.collisionCHSH φ c t p p' B α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)) atTop
      (𝓝 (2 * Real.sqrt 2 * visibility (volume.restrict B) (fun x => L.outMomenta φ (p + x))
        fun x => L.outMomenta φ (p' + x))) :=
  echo_chsh (fun t => memLp_wholePacket hR hD h t) (isPacket_outMomenta hR hD h).memLp_two
    (tendsto_momenta hR hD h hc) p p' B hα h0

/-- **Small selections in two directions outside of the beam**: `S` comes as close as one likes to the
value of the two directions for the amplitude `scatteredMomenta`. -/
theorem collision_chsh_small (hc : 0 < c) {k : ℝ} {n n' : Direction} (hn : φ (k • (n : Space3)) = 0)
    (hn' : φ (k • (n' : Space3)) = 0) (h0 : L.scatteredMomenta φ (k • (n : Space3)) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop,
      directionCHSH (fun n => L.scatteredMomenta φ (k • (n : Space3))) n n' - δ <
        L.collisionCHSH φ c t (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2)
          (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have e1 : L.outMomenta φ (k • (n : Space3)) = L.scatteredMomenta φ (k • (n : Space3)) := by
    rw [outMomenta, hn, zero_add]
  have e2 : L.outMomenta φ (k • (n' : Space3)) = L.scatteredMomenta φ (k • (n' : Space3)) := by
    rw [outMomenta, hn', zero_add]
  have h1 := echo_chsh_small (c := c) (fun t => memLp_wholePacket hR hD h t) (isPacket_outMomenta hR hD h).memLp_two
    (tendsto_momenta hR hD h hc) (p := k • (n : Space3)) (p' := k • (n' : Space3)) (isPacket_outMomenta hR hD h).continuous one_pos
    (fun _ _ => rfl) (fun _ _ => rfl) (by rw [e1]; exact h0) hδ
  rw [directionCHSH_eq (Or.inl h0)]
  rw [e1, e2] at h1
  exact h1

/-- The scattered atoms of an s-wave amplitude `f₀`: `(ik/2π) f₀ ∫ φ(ke) dΩ(e)`, the same in every direction. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.evenShare (f₀ : ℂ) (φ : Space3 → ℂ) (k : ℝ) : ℂ :=
  Complex.I / (2 * Real.pi * k) * (f₀ * ((k ^ 2 : ℝ) * ∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle))

omit hR hD h in
lemma _root_.PhyslibColdAtoms.Scattering.norm_evenShare (f₀ : ℂ) (φ : Space3 → ℂ) {k : ℝ} (hk : 0 < k) :
    ‖evenShare f₀ φ k‖ = k / (2 * Real.pi) * (‖f₀‖ * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖) := by
  have hπ := Real.pi_pos
  have e : (2 * Real.pi * k : ℂ) = ((2 * Real.pi * k : ℝ) : ℂ) := by push_cast; ring
  rw [evenShare, norm_mul, e, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)]
  field_simp

/-- **The scattered atoms are spread nearly evenly** if the amplitude hardly changes over the packet and the
directions, `|f - f₀| ≤ ρ|f₀|`, and the beam does not cancel in the sum over its directions. -/
theorem norm_scatteredMomenta_sub_le {k A ρ : ℝ} {f₀ : ℂ} (hk : k ∈ Icc k₁ k₂) (hρ : 0 ≤ ρ)
    (hf : ∀ e n : Direction, ‖L.fullAmplitude k e n - f₀‖ ≤ ρ * ‖f₀‖)
    (hA : ∫ e : Direction, ‖φ (k • (e : Space3))‖ ∂solidAngle ≤ A * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖)
    (n : Direction) : ‖L.scatteredMomenta φ (k • (n : Space3)) - evenShare f₀ φ k‖ ≤ A * ρ * ‖evenShare f₀ φ k‖ := by
  have hπ := Real.pi_pos
  have hk0 := h.pos.trans_le hk.1
  obtain ⟨b, hb'⟩ : ∃ b, b = ∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle := ⟨_, rfl⟩
  have hn1 : ‖Complex.I / (2 * Real.pi * k : ℂ)‖ = 1 / (2 * Real.pi * k) := by
    have e : (2 * Real.pi * k : ℂ) = ((2 * Real.pi * k : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := norm_haloAmplitude_sub_le hR hD h (f₀ := f₀) (δ := ρ * ‖f₀‖) n hk fun e _ => hf e n
  rw [norm_evenShare f₀ φ hk0, scatteredMomenta_ray φ n hk0, evenShare, ← mul_sub, norm_mul, hn1]
  rw [← hb'] at h1 hA ⊢
  have h2 : ρ * ‖f₀‖ * (k ^ 2 * ∫ e : Direction, ‖φ (k • (e : Space3))‖ ∂solidAngle) ≤
      ρ * ‖f₀‖ * (k ^ 2 * (A * ‖b‖)) := by gcongr
  calc _ ≤ 1 / (2 * Real.pi * k) * (ρ * ‖f₀‖ * (k ^ 2 * (A * ‖b‖))) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by field_simp

/-- **A bound for two directions**: if the amplitude hardly changes over the packet and the directions,
`|f - f₀| ≤ ρ|f₀|`, and the beam does not cancel in the sum over its directions, `∫ |φ| ≤ A |∫ φ|`, then
`S ≥ 2√2 (1 - 2(Aρ)²/(1 - Aρ)²)`. For a beam with one phase `A = 1`. -/
theorem chsh_scatteredMomenta_ge {k A ρ : ℝ} {f₀ : ℂ} (hk : k ∈ Icc k₁ k₂) (hf₀ : f₀ ≠ 0) (hρ : 0 ≤ ρ)
    (hf : ∀ e n : Direction, ‖L.fullAmplitude k e n - f₀‖ ≤ ρ * ‖f₀‖)
    (hb : ∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle ≠ 0)
    (hA : ∫ e : Direction, ‖φ (k • (e : Space3))‖ ∂solidAngle ≤ A * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖)
    (hs : A * ρ < 1) (n n' : Direction) :
    (∀ n : Direction, L.scatteredMomenta φ (k • (n : Space3)) ≠ 0) ∧
      2 * Real.sqrt 2 * (1 - 2 * (A * ρ) ^ 2 / (1 - A * ρ) ^ 2) ≤
        directionCHSH (fun n => L.scatteredMomenta φ (k • (n : Space3))) n n' := by
  have hπ := Real.pi_pos
  have hk0 := h.pos.trans_le hk.1
  have close := norm_scatteredMomenta_sub_le hR hD h hk hρ hf hA
  have hg0 : 0 < ‖evenShare f₀ φ k‖ := by
    have := norm_pos_iff.2 hf₀
    have := norm_pos_iff.2 hb
    rw [norm_evenShare f₀ φ hk0]; positivity
  generalize evenShare f₀ φ k = g at *
  have hlt : A * ρ * ‖g‖ < ‖g‖ := by nlinarith
  refine ⟨fun n => norm_pos_iff.1 (norm_pos_of_close close hlt n).2, ?_⟩
  refine le_trans (le_of_eq ?_) (chsh_ge_of_close close hlt n n')
  have h1 : 1 - A * ρ ≠ 0 := (sub_pos.2 hs).ne'
  have e : ‖g‖ - A * ρ * ‖g‖ = (1 - A * ρ) * ‖g‖ := by ring
  rw [e]
  field_simp

end LongTail

namespace SixTail

variable {L : LongTail} {D R κ : ℝ} (H : SixTail L D R κ)
include H

/-- At low energy the amplitude is nearly the same for all beams and all directions. -/
lemma exists_isotropic (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, L.amplitude k ≠ 0 ∧
      ∀ e n : Direction, ‖L.fullAmplitude k e n - L.amplitude k‖ ≤ ρ * ‖L.amplitude k‖ := by
  have hz : (0 : ℝ) < ‖((-L.scatteringLength : ℝ) : ℂ)‖ := norm_pos_iff.2 (by exact_mod_cast neg_ne_zero.2 ha)
  have h1 := ((L.tendsto_amplitude h0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).norm
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, ∀ k, E k = 9 / 8 * (R * (k * R) ^ 2) + D * k ^ 2 * (75 / 32 / R + 680 * k) :=
    ⟨_, fun _ => rfl⟩
  have h2 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have c1 : Continuous E := by rw [funext hE]; fun_prop
    have h3 := c1.tendsto 0
    rw [hE] at h3
    simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h3 := (h1.const_mul ρ).eventually (lt_mem_nhds (mul_pos hρ hz))
  have h4 : ∀ᶠ k in 𝓝[>] (0 : ℝ), E k < ρ * ‖L.amplitude k‖ :=
    h2.eventually_lt (h1.const_mul ρ) (mul_pos hρ hz)
  obtain ⟨k₀, hk₀, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((h1.eventually (lt_mem_nhds hz)).and (h4.and (Ioo_mem_nhdsGT H.κ_pos)))
  refine ⟨k₀, hk₀, fun k hk => ?_⟩
  obtain ⟨a, b, d⟩ := hs hk
  refine ⟨norm_pos_iff.1 a, fun e n => ?_⟩
  exact (H.norm_sub_sWave_le hk.1 d.2.le (norm_direction e) n).trans ((hE k).symm.le.trans b.le)

/-- **A slow colliding packet violates the CHSH inequality almost as much as quantum mechanics allows**, with a
hard core, every partial wave and the whole `1/r⁶` tail. For every `δ > 0` there is a wave number `k₀` such that
for every packet and every sphere `|K| = k < k₀` in it, two directions without beam give `S > 2√2 - δ`: for
all small enough selections, laser phases that suit them, and all late enough times. -/
theorem collision_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ {φ : Space3 → ℂ} {k₁ k₂ c : ℝ}, IsPacket k₁ k₂ φ → 0 < c → ∀ k ∈ Ioo 0 k₀,
      ∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle ≠ 0 →
      ∫ e : Direction, ‖φ (k • (e : Space3))‖ ∂solidAngle ≤
        A * ‖∫ e : Direction, φ (k • (e : Space3)) ∂solidAngle‖ →
      ∀ n n' : Direction, φ (k • (n : Space3)) = 0 → φ (k • (n' : Space3)) = 0 →
        ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 - δ <
          L.collisionCHSH φ c t (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2)
            (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ρ, hρ, hs, hv⟩ : ∃ ρ : ℝ, 0 < ρ ∧ A * ρ < 1 ∧
      2 * Real.sqrt 2 - δ / 2 < 2 * Real.sqrt 2 * (1 - 2 * (A * ρ) ^ 2 / (1 - A * ρ) ^ 2) := by
    have d1 : Continuous fun ρ : ℝ => 2 * (A * ρ) ^ 2 := by fun_prop
    have d2 : Continuous fun ρ : ℝ => (1 - A * ρ) ^ 2 := by fun_prop
    have d3 : ContinuousAt (fun ρ : ℝ => 2 * (A * ρ) ^ 2 / (1 - A * ρ) ^ 2) 0 :=
      d1.continuousAt.div d2.continuousAt (by norm_num)
    have c1 : ContinuousAt (fun ρ : ℝ => 2 * Real.sqrt 2 * (1 - 2 * (A * ρ) ^ 2 / (1 - A * ρ) ^ 2)) 0 :=
      continuousAt_const.mul (continuousAt_const.sub d3)
    have c2 : ContinuousAt (fun ρ : ℝ => A * ρ) 0 := by fun_prop
    have h1 := c1.eventually (lt_mem_nhds (show 2 * Real.sqrt 2 - δ / 2 <
      2 * Real.sqrt 2 * (1 - 2 * (A * 0) ^ 2 / (1 - A * 0) ^ 2) by norm_num; exact hδ))
    have h2 := c2.eventually (gt_mem_nhds (show A * 0 < 1 by norm_num))
    obtain ⟨ρ, ⟨a, b⟩, d⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨ρ, d, b, a⟩
  obtain ⟨k₀, hk₀, hiso⟩ := H.exists_isotropic h0 ha hρ
  refine ⟨k₀, hk₀, fun {φ k₁ k₂ c} h hc k hk hb hA n n' hn hn' => ?_⟩
  have hkm : k ∈ Icc k₁ k₂ := by
    by_contra hkm
    refine hb ?_
    have e : ∀ e : Direction, φ (k • (e : Space3)) = 0 := fun e => h.range _ fun hs => hkm (by
      have h5 : ‖k • (e : Space3)‖ ∈ Icc k₁ k₂ := hs
      rwa [LongTail.norm_ray hk.1] at h5)
    simp only [e, integral_zero]
  obtain ⟨hf₀, hf⟩ := hiso k hk
  obtain ⟨hne, hge⟩ := LongTail.chsh_scatteredMomenta_ge H.core_lt H.tail_le h hkm hf₀ hρ.le hf hb hA hs n n'
  obtain ⟨η₀, hη₀, hη⟩ := LongTail.collision_chsh_small H.core_lt H.tail_le h hc hn hn' (hne n) (half_pos hδ)
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨α, hα⟩ := hη η hηm
  refine ⟨α, hα.mono fun t ht => ?_⟩
  linarith

end SixTail

end PhyslibColdAtoms.Scattering
