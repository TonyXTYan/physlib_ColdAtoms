/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CutPacket
import PhyslibColdAtoms.Scattering.FlightsInFlow
import PhyslibColdAtoms.Scattering.PairMomentum
import PhyslibColdAtoms.Scattering.SourcedMotion

/-!
# How fast the wave of a collision settles

## Overview

After a collision the momenta settle to those that the scattering operator gives. Here is how fast. The free packet with the
final momenta, set to zero near the core, solves the equation of motion of the two atoms up to a source that falls like
`1/t²` (`CutPacket`). From the time `t` on the source adds up to at most `C M/t`, and this bounds the distance of the exact
wave from its final momenta (`SourcedMotion`).

## Key results

* `LongTail.cutWave` : the free packet, set to zero near the core.
* `LongTail.norm_settled_sub_le` gives the coefficient `LongTail.settlingRate` explicitly in terms
  of the weighted cutoff derivatives, the potential bounds, the wave number interval and the free dispersion.
  The cutoff and both derivative bounds are explicit functions of the radii.
* `LongTail.norm_settled_sub_le_add` allows the final momenta to differ from this packet.
* `LongTail.exists_settling_rate` : **the momenta settle at least as fast as `1/t`**.
* `LongTail.exists_settling_rate_add` : the same for final momenta that come close to such a packet.

## Hypotheses

A core with the wave zero on it, a bounded potential, and `|U| ≤ D/r⁶` from some distance on. The final momenta have wave numbers
from `k₁ > 0` to `k₂` and two bounded slopes along each ray, `RayBounds`. `MomentaSlopes` shows
that a beam with two such slopes gives such momenta.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff ComplexConjugate

namespace LongTail

/-! ## A. The free packet, set to zero near the core -/

section Cut

variable {L : LongTail} {a b c k₁ k₂ : ℝ} (ha : 0 < a) (hab : a < b) {θ : Space3 → ℂ} (h : IsPacket k₁ k₂ θ)
include h

omit h in
lemma memLp_cut_mul {f : Space3 → ℂ} (hf : MemLp f 2) : MemLp (fun x => coreCut ha hab x * f x) 2 :=
  hf.of_le ((smooth_coreCut ha hab).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun x => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_coreCut_le ha hab x))

/-- **The free packet, set to zero near the core**, as a wave of the two atoms. -/
noncomputable def cutWave (L : LongTail) (c t : ℝ) : Waves L.core :=
  (memLp_beyond (memLp_cut_mul ha hab (memLp_freePacket (c := c) h t)) L.core).toLp _

omit h in
/-- The norm of a wave from the integral over all of space. -/
lemma norm_toLp_beyond_le {f g : Space3 → ℂ} (hf : MemLp f 2 (beyondCore L.core)) (hg : MemLp g 2) (hfg : ∀ x, ‖f x‖ ≤ ‖g x‖) {B : ℝ}
    (B0 : 0 ≤ B) (hB : ∫ x, ‖g x‖ ^ 2 ≤ B ^ 2) : ‖hf.toLp f‖ ≤ B := by
  refine le_of_sq_le_sq ?_ B0
  rw [norm_toLp_sq_measure]
  have i1 : Integrable fun x => ‖g x‖ ^ 2 := hg.integrable_norm_pow two_ne_zero
  exact (integral_mono (hf.integrable_norm_pow two_ne_zero) i1.integrableOn fun x => pow_le_pow_left₀ (norm_nonneg _) (hfg x) 2).trans
    ((setIntegral_le_integral i1 (ae_of_all _ fun x => sq_nonneg _)).trans hB)

/-- Its slope in time. -/
lemma hasDerivAt_cutWave (hc : 0 < c) (t : ℝ) : HasDerivAt (cutWave ha hab h L c)
    ((-(Complex.I * c)) • (memLp_beyond (memLp_cut_mul ha hab (memLp_freePacket (c := c) h.energyAmp t)) L.core).toLp _) t := by
  obtain ⟨K, hK⟩ : ∃ K, K = waveNorm * (c * k₂ ^ 2) ^ 2 * √(∫ K, ‖θ K‖ ^ 2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; have := waveNorm_nonneg; positivity
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => (s - t) ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have m1 := memLp_freePacket (c := c) (h.stepAmp c (s - t)) t
    have e : cutWave ha hab h L c s - cutWave ha hab h L c t - (s - t) •
        ((-(Complex.I * c)) • (memLp_beyond (memLp_cut_mul ha hab (memLp_freePacket (c := c) h.energyAmp t)) L.core).toLp _) =
        (memLp_beyond (memLp_cut_mul ha hab m1) L.core).toLp _ := by
      have rs : ∀ v : Waves L.core, (s - t) • v = ((s - t : ℝ) : ℂ) • v := fun v => RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
      rw [cutWave, cutWave, rs, smul_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub, ← MemLp.toLp_sub]
      refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← h.freePacket_step c s t x]
      ring
    rw [e]
    refine norm_toLp_beyond_le _ m1 (fun x => ?_) (by positivity) (by rw [hK]; exact h.integral_sq_step_le hc s t)
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_coreCut_le ha hab x)
  · have h1 : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    simpa [sq] using ((Asymptotics.isBigO_refl (fun s : ℝ => s - t) (𝓝 t)).mul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 h1))

/-- The curvature of the free packet is square integrable. -/
lemma memLp_laplacian_freePacket (t : ℝ) : MemLp (Δ (freePacket θ c t)) 2 := by
  rw [show Δ (freePacket θ c t) = fun x => -freePacket (energyAmp θ) c t x from funext (h.laplacian_freePacket c t)]
  exact (memLp_freePacket h.energyAmp t).neg

/-- The energy of the cut packet. -/
lemma cutWave_eq_resolvent (hca : L.core < a) (t : ℝ) : ∃ g : Waves L.core, cutWave ha hab h L c t = L.energyOn.resolvent g ∧
    g =ᵐ[beyondCore L.core] fun x => coreCut ha hab x * energyOf L.lifted (freePacket θ c t) x -
      2 * (∑ i, fderiv ℝ (coreCut ha hab) x (axis i) * fderiv ℝ (freePacket θ c t) x (axis i)) - (Δ (coreCut ha hab)) x * freePacket θ c t x := by
  have sj := smooth_coreCut ha hab
  have sf := h.contDiff_freePacket c t
  have mf := memLp_freePacket (c := c) h t
  have mfi : ∀ i, MemLp (fun x => fderiv ℝ (freePacket θ c t) x (axis i)) 2 := fun i => by
    simp only [h.fderiv_freePacket]; exact memLp_freePacket (h.slopeAmp i) t
  obtain ⟨B, B0, hB⟩ := exists_coreCut_bound ha hab
  have h6 : ∀ {y : ℝ} (x : Space3), 0 ≤ y → y * (1 + ‖x‖) ^ 6 ≤ B → y ≤ B := fun {y} x hy hyB =>
    (le_mul_of_one_le_right hy (one_le_pow₀ (by linarith [norm_nonneg x]))).trans hyB
  have bd : ∀ {u f : Space3 → ℂ}, Continuous u → (∀ x, ‖u x‖ ≤ B) → MemLp f 2 → MemLp (fun x => u x * f x) 2 := fun {u f} hu hb hf =>
    hf.of_le_mul (c := B) (hu.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  have m1 : ∀ i, MemLp (fun x => fderiv ℝ (fun y => coreCut ha hab y * freePacket θ c t y) x (axis i)) 2 := fun i => by
    simp only [fderiv_product sj sf]
    exact (memLp_cut_mul ha hab (mfi i)).add (bd (contDiff_along sj _).continuous (fun x => h6 x (norm_nonneg _) ((hB x).2.1 i)) mf)
  have m2 : MemLp (Δ fun y => coreCut ha hab y * freePacket θ c t y) 2 := by
    rw [show (Δ fun y => coreCut ha hab y * freePacket θ c t y) = _ from funext (laplacian_product sj sf)]
    refine ((memLp_cut_mul ha hab (memLp_laplacian_freePacket h t)).add ((memLp_finsetSum _ fun i _ =>
      bd (contDiff_along sj (axis i)).continuous (fun x => h6 x (norm_nonneg _) ((hB x).2.1 i)) (mfi i)).const_mul 2)).add
        (bd (continuous_laplacian_smooth sj) (fun x => h6 x (norm_nonneg _) (hB x).2.2) mf)
  exact ⟨_, L.resolvent_smooth (sj.mul sf) (tsupport_coreCut_mul ha hab hca _) (memLp_cut_mul ha hab mf) m1 m2,
    (MemLp.coeFn_toLp _).trans (ae_of_all _ fun x => energyOf_product _ sj sf x)⟩

end Cut

/-! ## B. The rate -/

section Rate

variable {L : LongTail} {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)

/-- The part of a wave beyond the core. -/
private noncomputable abbrev part (L : LongTail) : SquareIntegrable →L[ℂ] Waves L.core :=
  LpToLpRestrictCLM Space3 ℂ ℂ (volume : Measure Space3) 2 {x : Space3 | L.core < ‖x‖}

private lemma part_ae (v : SquareIntegrable) : part L v =ᵐ[beyondCore L.core] v := LpToLpRestrictCLM_coeFn ℂ _ _

private lemma norm_part_sq (v : SquareIntegrable) : ‖part L v‖ ^ 2 = ∫ x in {x : Space3 | L.core < ‖x‖}, ‖v x‖ ^ 2 := by
  have h1 := norm_toLp_sq_measure (memLp_beyond (Lp.memLp v) L.core)
  rw [← h1]
  congr 2

private lemma norm_part_le (v : SquareIntegrable) : ‖part L v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_part_sq, norm_sq_eq_integral]
  exact setIntegral_le_integral ((Lp.memLp v).integrable_norm_pow two_ne_zero) (ae_of_all _ fun x => sq_nonneg _)

private lemma norm_eq_part {v : SquareIntegrable} (hv : ∀ᵐ x : Space3, ‖x‖ ≤ L.core → v x = 0) : ‖v‖ = ‖part L v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_part_sq, norm_sq_eq_integral]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [hv] with x hx hx'
  rw [hx (not_lt.1 hx'), norm_zero]; norm_num

/-- The source estimate integrated over the rest of the flight uses the norm of `farOut`
outside the core. The error from cutting off the free packet uses its norm in all of space.
The cut runs from one unit to two units beyond the core. -/
noncomputable def flightBound (L : LongTail) (R D c k₁ k₂ : ℝ) : ℝ :=
  let B := L.sourceBound R D c k₁ k₂ (a := L.core + 1) (b := L.core + 2)
    (by linarith [L.core_nonneg]) (by linarith)
  let mr : MemLp farOut 2 (beyondCore L.core) := memLp_farOut.mono_measure Measure.restrict_le_self
  |c| * B * ‖mr.toLp farOut‖ + B * ‖memLp_farOut.toLp farOut‖

/-- The spatial comparison coefficient is nonnegative. -/
lemma flightBound_nonneg (L : LongTail) (R D c k₁ k₂ : ℝ) : 0 ≤ L.flightBound R D c k₁ k₂ := by
  unfold flightBound sourceBound
  dsimp only
  positivity

/-- The coefficient of `M/t` for the distance to the final momenta. For `t ≥ 1` both
terms of the flight bound fall at least as fast as `1/t`. The volume term also covers
`0 < t < 1`. The only cutoff data needed are the explicit bounds in `coreCutBound`. -/
noncomputable def settlingRate (L : LongTail) (R D c k₁ k₂ : ℝ) : ℝ :=
  2 * L.flightBound R D c k₁ k₂ / waveNorm + 2 * √(volume.real (shell k₁ k₂))

/-- The momentum comparison coefficient is nonnegative. -/
lemma settlingRate_nonneg (L : LongTail) (R D c k₁ k₂ : ℝ) :
    0 ≤ L.settlingRate R D c k₁ k₂ := by
  have := L.flightBound_nonneg R D c k₁ k₂
  unfold settlingRate waveNorm
  positivity

include hR hD

/-- The distance of the momenta from their final values is the one of the wave from the free packet with these. -/
lemma norm_settled_sub_packet (hc : 0 < c) (t : ℝ) (f : SquareIntegrable) {θ : Space3 → ℂ} (h : IsPacket k₁ k₂ θ) :
    ‖flight hR hD hc t f - (memLp_freePacket (c := c) h t).toLp _‖ = waveNorm * ‖settled hR hD hc t f - h.memLp.toLp θ‖ := by
  have hπ := Real.pi_pos
  obtain ⟨u, hu⟩ : ∃ u, u = flight hR hD hc t f := ⟨_, rfl⟩
  have mp := memLp_freePacket (c := c) h t
  have p1 := integral_norm_sq_momenta ((Lp.memLp u).sub mp)
  have p2 : ∫ x, ‖((u : Space3 → ℂ) - freePacket θ c t) x‖ ^ 2 = ‖u - mp.toLp _‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub u (mp.toLp _), mp.coeFn_toLp] with x hx hx'; rw [hx, Pi.sub_apply, Pi.sub_apply, hx'])
  have p3 : ‖settled hR hD hc t f - h.memLp.toLp θ‖ ^ 2 = ∫ K, ‖momenta ((u : Space3 → ℂ) - freePacket θ c t) K‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (settled hR hD hc t f) (h.memLp.toLp θ), (memLp_settled hR hD hc t f).coeFn_toLp, h.memLp.coeFn_toLp,
      momenta_sub (Lp.memLp u) mp, momenta_freePacket (c := c) h t] with K a1 a2 a3 a4 a5
    have a4' : momenta ((u : Space3 → ℂ) - freePacket θ c t) K = momenta u K - momenta (freePacket θ c t) K := a4
    have e : conj (energyPhase c t ‖K‖) * momenta u K - θ K = conj (energyPhase c t ‖K‖) * (momenta u K - energyPhase c t ‖K‖ * θ K) := by
      rw [mul_sub, ← mul_assoc, conj_energyPhase_mul, one_mul]
    rw [a1, Pi.sub_apply, settled, a2, a3, a4', a5, ← hu, e, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]
  rw [p2, ← p3] at p1
  rw [← hu]
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg waveNorm_nonneg (norm_nonneg _))).1 ?_
  rw [mul_pow, waveNorm_sq, ← p1]

/-- The wave beyond the core comes close to the cut packet at least as fast as `1/t`, and the cut packet to the free one. -/
private lemma rate_beyond (hc : 0 < c) (k₁ k₂ : ℝ) :
    let C := L.flightBound R D c k₁ k₂
    ∀ {θ : Space3 → ℂ} {M t : ℝ} {f : SquareIntegrable} (h : IsPacket k₁ k₂ θ),
    RayBounds M θ → 0 < t → scatteringOperator hR hD f = h.memLp.toLp θ →
      ‖flight hR hD hc t f - (memLp_freePacket (c := c) h t).toLp _‖ ≤ C * M / t + C * M / t ^ 2 := by
  have a0 : 0 < L.core + 1 := by linarith [L.core_nonneg]
  have hab : L.core + 1 < L.core + 2 := by linarith
  let B := L.sourceBound R D c k₁ k₂ a0 hab
  have B0 : 0 ≤ B := abs_nonneg _
  obtain ⟨N, hN⟩ : ∃ N, N = ‖(memLp_farOut).toLp farOut‖ := ⟨_, rfl⟩
  have mr : MemLp farOut 2 (beyondCore L.core) := memLp_farOut.mono_measure Measure.restrict_le_self
  obtain ⟨N', hN'⟩ : ∃ N', N' = ‖mr.toLp farOut‖ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := hN ▸ norm_nonneg _
  have N0' : 0 ≤ N' := hN' ▸ norm_nonneg _
  intro C θ M t f h hθ ht hf
  have hB {s : ℝ} (hs : 0 < s) := L.source_bound hD a0 hab hc h hθ hs
  have hC : C = c * B * N' + B * N := by
    rw [hN, hN']
    dsimp only [C, flightBound]
    rw [abs_of_pos hc]
  rw [hC]
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hθ.size 0)
  have mf := fun s => memLp_freePacket (c := c) h s
  -- the cut packet and the free one
  have near : ∀ s, 0 < s → ‖part L ((mf s).toLp _) - cutWave a0 hab h L c s‖ ≤ B * M / s ^ 2 * N' := fun s hs => by
    rw [hN']
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (part L ((mf s).toLp _)) (cutWave a0 hab h L c s), part_ae ((mf s).toLp _), ae_restrict_of_ae (mf s).coeFn_toLp,
      (memLp_beyond (memLp_cut_mul a0 hab (mf s)) L.core).coeFn_toLp, mr.coeFn_toLp] with x e1 e2 e3 e4 e5
    rw [e1, Pi.sub_apply, e2, e3, cutWave, e4, e5, Real.norm_of_nonneg (farOut_nonneg x)]
    exact (hB hs x).2
  -- the motion and the cut packet meet in the end
  have hM := isMeanFlight_iff.1 (isMeanFlight_flight hR hD hc f)
  have lim : Tendsto (fun s => ‖part L (flight hR hD hc s f) - cutWave a0 hab h L c s‖) atTop (𝓝 0) := by
    have l1 := tendsto_flight_after hR hD hc f
    have l2 : Tendsto (fun s : ℝ => B * M / s ^ 2 * N') atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B * M)).div_atTop (tendsto_pow_atTop (α := ℝ) two_ne_zero) |>.mul_const N'
    have l3 := l1.add l2
    rw [add_zero] at l3
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ l3
    filter_upwards [eventually_gt_atTop 0] with s hs
    have e : freeFlight c s (scatteringOperator hR hD f) = (mf s).toLp _ := by rw [hf, freeFlight, (isPacketMap_freePacket c s).extend_toLp h]
    rw [e]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (part L ((mf s).toLp _)) _).trans (add_le_add ?_ (near s hs))
    rw [← map_sub]; exact norm_part_le _
  choose g hg hg' using fun s => cutWave_eq_resolvent (L := L) (c := c) a0 hab h (by linarith) s
  have rate : ‖part L (flight hR hD hc t f) - cutWave a0 hab h L c t‖ ≤ c * B * N' * M / t := by
    refine hM.norm_sub_le_of_tendsto hc.ne' ht (fun s _ => hasDerivAt_cutWave a0 hab h hc s) (fun s _ => hg s) (fun s hs => ?_) lim
    have hs0 : 0 < s := ht.trans_le hs
    rw [show c * B * N' * M / s ^ 2 = c * (B * M / s ^ 2) * N' by ring, hN']
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    have mE := memLp_beyond (memLp_cut_mul a0 hab (memLp_freePacket (c := c) h.energyAmp s)) L.core
    have mw := memLp_beyond (memLp_cut_mul a0 hab (mf s)) L.core
    filter_upwards [Lp.coeFn_add ((-(Complex.I * c)) • mE.toLp _) ((Complex.I * c) • (g s - ((L.bound + 1 : ℝ) : ℂ) • cutWave a0 hab h L c s)),
      Lp.coeFn_smul (-(Complex.I * c)) (mE.toLp _), Lp.coeFn_smul (Complex.I * c) (g s - ((L.bound + 1 : ℝ) : ℂ) • cutWave a0 hab h L c s),
      Lp.coeFn_sub (g s) (((L.bound + 1 : ℝ) : ℂ) • cutWave a0 hab h L c s), Lp.coeFn_smul ((L.bound + 1 : ℝ) : ℂ) (cutWave a0 hab h L c s),
      mE.coeFn_toLp, mw.coeFn_toLp, hg' s, mr.coeFn_toLp] with x e1 e2 e3 e4 e5 e6 e7 e8 e9
    have e7' : cutWave a0 hab h L c s x = coreCut a0 hab x * freePacket θ c s x := e7
    rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, e4, Pi.sub_apply, e5, Pi.smul_apply, e6, e7', e8, e9, Real.norm_of_nonneg (farOut_nonneg x),
      energyOf, h.laplacian_freePacket, lifted]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hB hs0 x).1 hc.le |>.trans_eq (by ring))
    rw [show c * ‖_‖ = ‖Complex.I * c‖ * _ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hc.le], ← norm_mul]
    congr 1
    simp only [smul_eq_mul]
    push_cast; ring
  -- in all of space
  have mW := memLp_cut_mul a0 hab (mf t)
  have pW : part L (mW.toLp _) = cutWave a0 hab h L c t := by
    refine Lp.ext ?_
    filter_upwards [part_ae (mW.toLp _), ae_restrict_of_ae mW.coeFn_toLp, (memLp_beyond mW L.core).coeFn_toLp] with x e1 e2 e3
    rw [e1, e2, cutWave, e3]
  have r1 : ‖flight hR hD hc t f - mW.toLp _‖ ≤ c * B * N' * M / t := by
    rw [norm_eq_part (L := L), map_sub, pW]
    · exact rate
    · filter_upwards [flight_core hR hD hc t f, mW.coeFn_toLp, Lp.coeFn_sub (flight hR hD hc t f) (mW.toLp _)] with x e1 e2 e3 hx
      rw [e3, Pi.sub_apply, e1 hx, e2, coreCut_near a0 hab (by linarith), zero_mul, sub_zero]
  have r2 : ‖mW.toLp _ - (mf t).toLp _‖ ≤ B * M / t ^ 2 * N := by
    rw [norm_sub_rev, hN]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub ((mf t).toLp _) (mW.toLp _), (mf t).coeFn_toLp, mW.coeFn_toLp, memLp_farOut.coeFn_toLp] with x e1 e2 e3 e4
    rw [e1, Pi.sub_apply, e2, e3, e4, Real.norm_of_nonneg (farOut_nonneg x)]
    exact (hB ht x).2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mW.toLp _) _).trans (add_le_add (r1.trans ?_) (r2.trans ?_))
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  · rw [show B * M / t ^ 2 * N = B * N * M / t ^ 2 by ring]
    gcongr
    exact le_add_of_nonneg_left (by positivity)

/-- The distance to the final momenta at every positive time, with the coefficient
given by `settlingRate` for the specified potential bounds and wave number interval. -/
theorem norm_settled_sub_le (hc : 0 < c) {θ : Space3 → ℂ} {M t : ℝ} {f : SquareIntegrable}
    (h : IsPacket k₁ k₂ θ) (hθ : RayBounds M θ) (ht : 0 < t)
    (hf : scatteringOperator hR hD f = h.memLp.toLp θ) :
    ‖settled hR hD hc t f - scatteringOperator hR hD f‖ ≤ L.settlingRate R D c k₁ k₂ * M / t := by
  let C := L.flightBound R D c k₁ k₂
  have C0 : 0 ≤ C := L.flightBound_nonneg R D c k₁ k₂
  have w0 : 0 < waveNorm := Real.sqrt_pos.2 (by positivity)
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (shell k₁ k₂) := ⟨_, rfl⟩
  have V0 : 0 ≤ V := hV ▸ measureReal_nonneg
  rw [settlingRate, ← hV]
  change _ ≤ (2 * C / waveNorm + 2 * √V) * M / t
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hθ.size 0)
  rcases le_or_gt 1 t with h1 | h1
  · have h2 := rate_beyond hR hD hc k₁ k₂ h hθ ht hf
    rw [norm_settled_sub_packet hR hD hc t f h, ← hf] at h2
    have h3 : C * M / t ^ 2 ≤ C * M / t := by
      gcongr
      exact le_self_pow₀ h1 two_ne_zero
    have h4 : ‖settled hR hD hc t f - scatteringOperator hR hD f‖ ≤ 2 * C * M / t / waveNorm := by
      rw [le_div_iff₀ w0, mul_comm]
      exact (h2.trans (add_le_add le_rfl h3)).trans_eq (by ring)
    refine h4.trans ?_
    rw [show (2 * C / waveNorm + 2 * √V) * M / t = 2 * C * M / t / waveNorm + 2 * √V * M / t by ring]
    exact le_add_of_nonneg_right (by positivity)
  · have h2 : ‖scatteringOperator hR hD f‖ ≤ M * √V := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hf, norm_toLp_sq, mul_pow, Real.sq_sqrt V0, hV]
      have hs := (isCompact_shell k₁ k₂).measure_lt_top (μ := (volume : Measure Space3))
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := shell k₁ k₂) fun K hK => by rw [h.range K hK, norm_zero]; norm_num]
      have h3 := setIntegral_mono_on (g := fun _ => M ^ 2) (h.memLp.integrable_norm_pow two_ne_zero).integrableOn (integrableOn_const hs.ne)
        (isClosed_shell k₁ k₂).measurableSet fun K _ => pow_le_pow_left₀ (norm_nonneg _) (hθ.size K) 2
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h3
    have h3 := norm_sub_le (settled hR hD hc t f) (scatteringOperator hR hD f)
    rw [norm_settled, ← LinearIsometryEquiv.norm_map (scatteringOperator hR hD) f] at h3
    refine h3.trans ?_
    rw [le_div_iff₀ ht]
    calc _ ≤ (M * √V + M * √V) * 1 := by gcongr
      _ = 2 * √V * M := by ring
      _ ≤ _ := by rw [add_mul]; exact le_add_of_nonneg_left (by positivity)

/-- **How fast a collision settles.** At the time `t` the momenta are within `C M/t` of the final ones. `C` depends on the potential and the
range of the wave numbers, and `M` bounds the final amplitude and its two slopes along each ray. -/
theorem exists_settling_rate (hc : 0 < c) (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {θ : Space3 → ℂ} {M t : ℝ} {f : SquareIntegrable} (h : IsPacket k₁ k₂ θ),
    RayBounds M θ → 0 < t → scatteringOperator hR hD f = h.memLp.toLp θ →
      ‖settled hR hD hc t f - scatteringOperator hR hD f‖ ≤ C * M / t :=
  ⟨_, L.settlingRate_nonneg R D c k₁ k₂, fun h => norm_settled_sub_le hR hD hc h⟩

/-- For an approximate final packet, the error of approximation enters twice. -/
theorem norm_settled_sub_le_add (hc : 0 < c) {θ : Space3 → ℂ} {M t : ℝ}
    (f : SquareIntegrable) (h : IsPacket k₁ k₂ θ) (hθ : RayBounds M θ) (ht : 0 < t) :
    ‖settled hR hD hc t f - scatteringOperator hR hD f‖ ≤ L.settlingRate R D c k₁ k₂ * M / t +
      2 * ‖scatteringOperator hR hD f - h.memLp.toLp θ‖ := by
  obtain ⟨f', hf'⟩ : ∃ f', scatteringOperator hR hD f' = h.memLp.toLp θ := ⟨_, (scatteringOperator hR hD).apply_symm_apply _⟩
  have h1 := norm_settled_sub_le hR hD hc h hθ ht hf'
  have h2 : ‖settled hR hD hc t f - settled hR hD hc t f'‖ = ‖scatteringOperator hR hD f - scatteringOperator hR hD f'‖ := by
    rw [norm_settled_sub, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [← hf']
  have e : settled hR hD hc t f - scatteringOperator hR hD f = (settled hR hD hc t f - settled hR hD hc t f') +
      (settled hR hD hc t f' - scatteringOperator hR hD f') + (scatteringOperator hR hD f' - scatteringOperator hR hD f) := by abel
  rw [e]
  refine norm_add₃_le.trans ?_
  rw [h2, norm_sub_rev (scatteringOperator hR hD f')]
  linarith

/-- The same for final momenta that come close to such a packet: the rest counts twice at most. -/
theorem exists_settling_rate_add (hc : 0 < c) (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {θ : Space3 → ℂ} {M t : ℝ} (f : SquareIntegrable) (h : IsPacket k₁ k₂ θ),
    RayBounds M θ → 0 < t →
      ‖settled hR hD hc t f - scatteringOperator hR hD f‖ ≤ C * M / t + 2 * ‖scatteringOperator hR hD f - h.memLp.toLp θ‖ :=
  ⟨_, L.settlingRate_nonneg R D c k₁ k₂, fun f h => norm_settled_sub_le_add hR hD hc f h⟩

end Rate

end LongTail

end PhyslibColdAtoms.Scattering
