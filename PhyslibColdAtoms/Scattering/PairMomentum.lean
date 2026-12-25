/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.GaussianBell

/-!
# A pair with a total momentum that nobody records

## Overview

The relative wave of a pair can depend on its total momentum `P`. The collision and the pulses of a Bell test, which
move the two atoms by opposite momenta, leave `P` as it is. So `P` is a label: each value has its own relative wave
`Ψ P`, and the counts of all values add up. The best `S` is then `2√2 · 2|∫ O_P dP| / ∫ W_P dP`, with the overlap `O_P` and the
weight `W_P` of the two branches for each `P`.

## Key results

* `labelCorr`, `labelCorr_splitter` : the correlation of pairs with such a label; the overlaps add up.
* `labelCorr_eq_packetCorr` : it is that of one packet in the label and the offset together.
* `labelCorr_phase` : a phase that depends on the label alone, like that of the flight of the centre of mass, drops out.
* `fringe_chsh` : the best CHSH value of a fringe.
* `LongTail.settled`, `LongTail.tendsto_settled` : the momenta without the phase of the free flight, and their limit.
* `LongTail.tendsto_pairCHSH` : **`S` settles after the collision for any correlation** of total and relative momentum.

## Hypotheses

Those of `AllPackets` for the potential. The pulses are ideal for every total momentum and act long after the collision. The
relative wave depends continuously on `P` in the mean square.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology ENNReal ComplexConjugate

/-! ## A. Pairs with a label that nobody records -/

/-- The fringe of a Bell test with the overlap `O` and the weight `W`. -/
noncomputable def fringe (O : ℂ) (W φA φB : ℝ) : ℝ := -(2 * (ph (-(φA + φB)) * O).re / W)

/-- **The best CHSH value of a fringe** is `2√2 · 2|O|/W`. -/
theorem fringe_chsh (O : ℂ) (W : ℝ) :
    bellS (fringe O W) O.arg (O.arg + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * Real.sqrt 2 * (2 * ‖O‖ / W) := by
  have e0 : O = ‖O‖ * ph O.arg := by
    have := branchOverlap_eq (Measure.dirac ()) (fun _ => (1 : ℂ)) fun _ => O
    simpa [branchOverlap, branchPhase] using this
  have e : fringe O W = fun φA φB => 2 * ‖O‖ / W * -Real.cos (φA + φB - O.arg) + 0 := by
    funext φA φB
    have h1 : (ph (-(φA + φB)) * O).re = ‖O‖ * Real.cos (φA + φB - O.arg) := by
      conv_lhs => rw [e0]
      rw [mul_left_comm, ← ph_add, Complex.re_ofReal_mul, ph_re, ← Real.cos_neg]
      congr 2
      ring
    rw [fringe, h1]; ring
  rw [e, bellS_affine, bellS_cos_max]; ring

lemma tendsto_fringe_chsh {ι : Type*} {T : Filter ι} {O : ι → ℂ} {W : ι → ℝ} {O' : ℂ} {W' : ℝ} (hO : Tendsto O T (𝓝 O'))
    (hW : Tendsto W T (𝓝 W')) (h0 : W' ≠ 0) (a₀ a₁ b₀ b₁ : ℝ) :
    Tendsto (fun i => bellS (fringe (O i) (W i)) a₀ a₁ b₀ b₁) T (𝓝 (bellS (fringe O' W') a₀ a₁ b₀ b₁)) := by
  have h : ∀ φA φB, Tendsto (fun i => fringe (O i) (W i) φA φB) T (𝓝 (fringe O' W' φA φB)) := fun φA φB =>
    ((((Complex.continuous_re.tendsto _).comp (hO.const_mul (ph (-(φA + φB))))).const_mul 2).div hW h0).neg
  simp only [bellS]
  exact (((h _ _).add (h _ _)).add (h _ _)).sub (h _ _)

section Label

variable {Λ X : Type*} [MeasurableSpace Λ] [MeasurableSpace X] {ρ : Measure Λ} {ν : Measure X} {u w : Λ → X → ℂ}

/-- The correlation of pairs with a label `P` that nobody records, such as their total momentum: the mean over the
pairs, each value of the label with its weight. -/
noncomputable def labelCorr (ρ : Measure Λ) (ν : Measure X) (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : Λ → X → ℂ) : ℝ :=
  (∫ P, branchWeight ν (u P) (w P) * packetCorr ν U V (u P) (w P) ∂ρ) / ∫ P, branchWeight ν (u P) (w P) ∂ρ

lemma norm_branchOverlap_le {u w : X → ℂ} (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) :
    ‖branchOverlap ν u w‖ ≤ branchWeight ν u w / 2 := by
  rw [branchWeight, ← integral_div]
  refine norm_integral_le_of_norm_le ((integrable_weight hu hw).div_const 2) (ae_of_all _ fun x => ?_)
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖u x‖ - ‖w x‖)]

/-- With ideal pulses the overlaps of all values of the label add up. -/
theorem labelCorr_splitter (hu : ∀ P, MemLp (u P) 2 ν) (hw : ∀ P, MemLp (w P) 2 ν)
    (hO : Integrable (fun P => branchOverlap ν (u P) (w P)) ρ) (φA φB : ℝ) :
    labelCorr ρ ν (fun _ => splitter φA) (fun _ => splitter φB) u w =
      fringe (∫ P, branchOverlap ν (u P) (w P) ∂ρ) (∫ P, branchWeight ν (u P) (w P) ∂ρ) φA φB := by
  have e1 : ∀ P, branchWeight ν (u P) (w P) * packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) (u P) (w P) =
      -(2 * (ph (-(φA + φB)) * branchOverlap ν (u P) (w P)).re) := fun P => by
    rcases (branchWeight_nonneg ν (u P) (w P)).eq_or_lt with h0 | h0
    · have h1 := norm_branchOverlap_le (hu P) (hw P)
      rw [← h0, zero_div] at h1
      rw [← h0, norm_le_zero_iff.1 h1]; simp
    · rw [packetCorr_splitter_eq (hu P) (hw P) h0]; field_simp
  have e2 : ∫ P, (ph (-(φA + φB)) * branchOverlap ν (u P) (w P)).re ∂ρ =
      (ph (-(φA + φB)) * ∫ P, branchOverlap ν (u P) (w P) ∂ρ).re := by
    rw [← integral_const_mul]
    exact Complex.reCLM.integral_comp_comm (hO.const_mul _)
  rw [labelCorr, fringe]
  simp only [e1]
  rw [integral_neg, integral_const_mul, e2, neg_div]

/-- The same as one packet that depends on the label and the offset together, where this wave is square integrable. -/
theorem labelCorr_eq_packetCorr [SFinite ρ] [SFinite ν] (hu : ∀ P, MemLp (u P) 2 ν) (hw : ∀ P, MemLp (w P) 2 ν)
    (hu' : MemLp (fun y : Λ × X => u y.1 y.2) 2 (ρ.prod ν)) (hw' : MemLp (fun y : Λ × X => w y.1 y.2) 2 (ρ.prod ν))
    (h0 : 0 < branchWeight (ρ.prod ν) (fun y => u y.1 y.2) fun y => w y.1 y.2) (φA φB : ℝ) :
    labelCorr ρ ν (fun _ => splitter φA) (fun _ => splitter φB) u w =
      packetCorr (ρ.prod ν) (fun _ => splitter φA) (fun _ => splitter φB) (fun y => u y.1 y.2) fun y => w y.1 y.2 := by
  have i1 := integrable_overlap hu' hw'
  have i2 := integrable_weight hu' hw'
  rw [packetCorr_splitter_eq hu' hw' h0, labelCorr_splitter hu hw i1.integral_prod_left, fringe]
  simp only [branchOverlap, branchWeight]
  rw [integral_prod _ i1, integral_prod _ i2]

end Label

/-! ## B. The selections of a square-integrable wave -/

section Select

/-- The overlap of the selections `p + B` and `p' + B`. -/
noncomputable def selOverlap (p p' : Space3) (B : Set Space3) (G : Space3 → ℂ) : ℂ :=
  branchOverlap (volume.restrict B) (fun x => G (p + x)) fun x => G (p' + x)

/-- The weight of the selections `p + B` and `p' + B`. -/
noncomputable def selWeight (p p' : Space3) (B : Set Space3) (G : Space3 → ℂ) : ℝ :=
  branchWeight (volume.restrict B) (fun x => G (p + x)) fun x => G (p' + x)

variable (p p' : Space3) (B : Set Space3)

lemma memLp_sel {G : Space3 → ℂ} (h : MemLp G 2) (q : Space3) : MemLp (fun x => G (q + x)) 2 (volume.restrict B) :=
  (h.comp_measurePreserving (measurePreserving_add_left volume q)).restrict B

lemma sel_congr {G G' : Space3 → ℂ} (h : G =ᵐ[volume] G') :
    selOverlap p p' B G = selOverlap p p' B G' ∧ selWeight p p' B G = selWeight p p' B G' := by
  have a : ∀ q : Space3, ∀ᵐ x ∂(volume.restrict B), G (q + x) = G' (q + x) := fun q => by
    have h1 : ∀ᵐ x : Space3, G (q + x) = G' (q + x) :=
      (measurePreserving_add_left (volume : Measure Space3) q).quasiMeasurePreserving.ae (p := fun K => G K = G' K) h
    exact ae_restrict_of_ae h1
  constructor
  · refine integral_congr_ae ?_
    filter_upwards [a p, a p'] with x h1 h2
    simp only [h1, h2]
  · refine integral_congr_ae ?_
    filter_upwards [a p, a p'] with x h1 h2
    simp only [h1, h2]

lemma selWeight_nonneg (G : Space3 → ℂ) : 0 ≤ selWeight p p' B G := branchWeight_nonneg _ _ _

lemma norm_selOverlap_le {G : Space3 → ℂ} (h : MemLp G 2) : ‖selOverlap p p' B G‖ ≤ selWeight p p' B G / 2 :=
  norm_branchOverlap_le (memLp_sel B h p) (memLp_sel B h p')

lemma integral_sel_le {G : Space3 → ℂ} (h : MemLp G 2) (q : Space3) :
    ∫ x in B, ‖G (q + x)‖ ^ 2 ≤ ∫ K, ‖G K‖ ^ 2 := by
  have i1 : Integrable fun K => ‖G K‖ ^ 2 := h.integrable_norm_pow two_ne_zero
  refine (setIntegral_le_integral (i1.comp_add_left q) (ae_of_all _ fun x => sq_nonneg _)).trans (le_of_eq ?_)
  exact integral_add_left_eq_self (fun K => ‖G K‖ ^ 2) q

lemma selWeight_le (G : SquareIntegrable) : selWeight p p' B G ≤ 2 * ‖G‖ ^ 2 := by
  have h := Lp.memLp G
  rw [selWeight, branchWeight, integral_add ((memLp_sel B h p).integrable_norm_pow two_ne_zero)
    ((memLp_sel B h p').integrable_norm_pow two_ne_zero), norm_sq_eq_integral]
  linarith [integral_sel_le B h p, integral_sel_le B h p']

/-- Both depend continuously on the wave. -/
lemma continuous_sel : Continuous (fun G : SquareIntegrable => selOverlap p p' B G) ∧
    Continuous fun G : SquareIntegrable => selWeight p p' B G := by
  have key : ∀ G₀ : SquareIntegrable, Tendsto (fun G : SquareIntegrable => selOverlap p p' B G) (𝓝 G₀) (𝓝 (selOverlap p p' B G₀)) ∧
      Tendsto (fun G : SquareIntegrable => selWeight p p' B G) (𝓝 G₀) (𝓝 (selWeight p p' B G₀)) := fun G₀ => by
    have h : ∀ q : Space3, Tendsto (fun G : SquareIntegrable => ∫ x in B, ‖G (q + x) - G₀ (q + x)‖ ^ 2) (𝓝 G₀) (𝓝 0) := fun q => by
      have h1 : Tendsto (fun G : SquareIntegrable => ‖G - G₀‖ ^ 2) (𝓝 G₀) (𝓝 0) := by
        have : Continuous fun G : SquareIntegrable => ‖G - G₀‖ ^ 2 := by fun_prop
        simpa using this.tendsto G₀
      refine squeeze_zero (fun G => integral_nonneg fun x => sq_nonneg _) (fun G => ?_) h1
      refine (integral_sel_le B ((Lp.memLp G).sub (Lp.memLp G₀)) q).trans (le_of_eq ?_)
      rw [norm_sq_eq_integral]
      exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub G G₀] with x hx; rw [hx])
    exact tendsto_overlap_weight (fun G => memLp_sel B (Lp.memLp G) p) (fun G => memLp_sel B (Lp.memLp G) p')
      (memLp_sel B (Lp.memLp G₀) p) (memLp_sel B (Lp.memLp G₀) p') (h p) (h p')
  exact ⟨continuous_iff_continuousAt.2 fun G => (key G).1, continuous_iff_continuousAt.2 fun G => (key G).2⟩

end Select

/-! ## C. The collision, one total momentum after the other -/

/-- **The CHSH value of pairs with a total momentum `P`** that nobody records. The relative wave `Ψ P` belongs to the
pairs with the total momentum `P`. The pulses move the two atoms by opposite momenta, so they leave `P` as it is and
take the relative momentum `p + x` to `p' + x` for every `P`. The flight of the centre of mass gives both branches
the same phase, which drops out (`labelCorr_phase`). -/
noncomputable def pairCHSH {Λ : Type*} [MeasurableSpace Λ] (ρ : Measure Λ) (c t : ℝ) (Ψ : Λ → Space3 → ℂ) (p p' : Space3)
    (B : Set Space3) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φA φB => labelCorr ρ (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
    (fun P => echoBranch c t (momenta (Ψ P)) p p') fun P => echoBranch c t (momenta (Ψ P)) p' p) a₀ a₁ b₀ b₁

/-- A phase that depends on the label alone, like that of the flight of the centre of mass, drops out. -/
lemma labelCorr_phase {Λ X : Type*} [MeasurableSpace Λ] [MeasurableSpace X] {ρ : Measure Λ} {ν : Measure X}
    {u w : Λ → X → ℂ} (hu : ∀ P, MemLp (u P) 2 ν) (hw : ∀ P, MemLp (w P) 2 ν)
    (hO : Integrable (fun P => branchOverlap ν (u P) (w P)) ρ) (z : Λ → ℂ) (hz : ∀ P, ‖z P‖ = 1) (φA φB : ℝ) :
    labelCorr ρ ν (fun _ => splitter φA) (fun _ => splitter φB) (fun P x => z P * u P x) (fun P x => z P * w P x) =
      labelCorr ρ ν (fun _ => splitter φA) (fun _ => splitter φB) u w := by
  have e1 : ∀ P, branchOverlap ν (fun x => z P * u P x) (fun x => z P * w P x) = branchOverlap ν (u P) (w P) := fun P => by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 : conj (z P) * z P = 1 := by rw [Complex.conj_mul', hz]; simp
    simp only [map_mul]
    linear_combination (conj (u P x) * w P x) * h1
  have e2 : ∀ P, branchWeight ν (fun x => z P * u P x) (fun x => z P * w P x) = branchWeight ν (u P) (w P) := fun P => by
    simp only [branchWeight, norm_mul, hz, one_mul]
  rw [labelCorr_splitter hu hw hO, labelCorr_splitter (fun P => (hu P).const_mul _) (fun P => (hw P).const_mul _)
    (by simpa only [e1] using hO)]
  simp only [e1, e2]

namespace LongTail

variable {L : LongTail} {c : ℝ} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)

section Family

include hR hD

lemma memLp_settled (hc : 0 < c) (t : ℝ) (f : SquareIntegrable) :
    MemLp (fun K => conj (energyPhase c t ‖K‖) * momenta (flight hR hD hc t f) K) 2 := by
  have cE : Continuous fun K : Space3 => conj (energyPhase c t ‖K‖) :=
    Complex.continuous_conj.comp ((continuous_energyPhase c t).comp continuous_norm)
  have mM := memLp_momenta (Lp.memLp (flight hR hD hc t f))
  refine mM.congr_norm (cE.aestronglyMeasurable.mul mM.aestronglyMeasurable) (ae_of_all _ fun K => ?_)
  rw [norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]

/-- The momenta at the time `t` without the phase of the free flight. -/
noncomputable def settled (hc : 0 < c) (t : ℝ) (f : SquareIntegrable) : SquareIntegrable :=
  (memLp_settled hR hD hc t f).toLp _

/-- They keep every distance. -/
lemma norm_settled_sub (hc : 0 < c) (t : ℝ) (f g : SquareIntegrable) :
    ‖settled hR hD hc t f - settled hR hD hc t g‖ = ‖f - g‖ := by
  have hπ := Real.pi_pos
  obtain ⟨u, hu⟩ : ∃ u, u = flight hR hD hc t f := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = flight hR hD hc t g := ⟨_, rfl⟩
  have h1 : ‖u - v‖ = waveNorm * ‖f - g‖ := by rw [hu, hv, ← map_sub, norm_flight]
  have p1 := integral_norm_sq_momenta ((Lp.memLp u).sub (Lp.memLp v))
  have p2 : ∫ x, ‖((u : Space3 → ℂ) - v) x‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub u v] with x hx; rw [hx])
  have p3 : ‖settled hR hD hc t f - settled hR hD hc t g‖ ^ 2 = ∫ K, ‖momenta ((u : Space3 → ℂ) - v) K‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (settled hR hD hc t f) (settled hR hD hc t g), (memLp_settled hR hD hc t f).coeFn_toLp,
      (memLp_settled hR hD hc t g).coeFn_toLp, momenta_sub (Lp.memLp u) (Lp.memLp v)] with K a1 a2 a3 a4
    have a4' : momenta ((u : Space3 → ℂ) - v) K = momenta u K - momenta v K := a4
    rw [a1, Pi.sub_apply, settled, settled, a2, a3, ← mul_sub, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul, a4',
      hu, hv]
  rw [p2, h1, mul_pow waveNorm, waveNorm_sq, ← p3] at p1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (mul_left_cancel₀ (by positivity) p1)

lemma continuous_settled (hc : 0 < c) (t : ℝ) : Continuous (settled hR hD hc t) :=
  (Isometry.of_dist_eq fun f g => by rw [dist_eq_norm, dist_eq_norm, norm_settled_sub]).continuous

lemma tendsto_settled (hc : 0 < c) (f : SquareIntegrable) :
    Tendsto (fun t => settled hR hD hc t f) atTop (𝓝 (scatteringOperator hR hD f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_momenta_flight hR hD hc f).sqrt
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun t => ?_
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (settled hR hD hc t f) (scatteringOperator hR hD f),
    (memLp_settled hR hD hc t f).coeFn_toLp] with K a1 a2
  have e : conj (energyPhase c t ‖K‖) * momenta (flight hR hD hc t f) K - scatteringOperator hR hD f K =
      conj (energyPhase c t ‖K‖) * (momenta (flight hR hD hc t f) K - energyPhase c t ‖K‖ * scatteringOperator hR hD f K) := by
    rw [mul_sub, ← mul_assoc, conj_energyPhase_mul, one_mul]
  rw [a1, Pi.sub_apply, settled, a2, e, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]

lemma norm_settled (hc : 0 < c) (t : ℝ) (f : SquareIntegrable) : ‖settled hR hD hc t f‖ = ‖f‖ := by
  have h0 : settled hR hD hc t 0 = 0 := by
    have a := norm_settled_sub hR hD hc t 0 (0 : SquareIntegrable)
    have b : ‖settled hR hD hc t (0 : SquareIntegrable)‖ = 0 := by
      have hz : (flight hR hD hc t (0 : SquareIntegrable)) = 0 := map_zero _
      have p1 := integral_norm_sq_momenta (Lp.memLp (flight hR hD hc t (0 : SquareIntegrable)))
      have p2 : ‖settled hR hD hc t (0 : SquareIntegrable)‖ ^ 2 =
          ∫ K, ‖momenta (flight hR hD hc t (0 : SquareIntegrable)) K‖ ^ 2 := by
        rw [norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_settled hR hD hc t (0 : SquareIntegrable)).coeFn_toLp] with K a2
        rw [settled, a2, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]
      rw [← p2, ← norm_sq_eq_integral, hz, norm_zero, zero_pow two_ne_zero] at p1
      have hπ := Real.pi_pos
      have p3 := (mul_eq_zero.1 p1).resolve_left (by positivity)
      exact pow_eq_zero_iff two_ne_zero |>.1 p3
    exact norm_eq_zero.1 b
  have := norm_settled_sub hR hD hc t f 0
  rwa [h0, sub_zero, sub_zero] at this

/-- After the mirror pulse and the second flight the overlap and the weight are those of `settled`. -/
lemma echo_eq_sel (hc : 0 < c) (t : ℝ) (f : SquareIntegrable) (p p' : Space3) (B : Set Space3) :
    branchOverlap (volume.restrict B) (echoBranch c t (momenta (flight hR hD hc t f)) p p')
        (echoBranch c t (momenta (flight hR hD hc t f)) p' p) = selOverlap p p' B (settled hR hD hc t f) ∧
      branchWeight (volume.restrict B) (echoBranch c t (momenta (flight hR hD hc t f)) p p')
        (echoBranch c t (momenta (flight hR hD hc t f)) p' p) = selWeight p p' B (settled hR hD hc t f) := by
  obtain ⟨e1, e2⟩ := echo_facts (c := c) (t := t) (ν := volume.restrict B) (momenta (flight hR hD hc t f)) p p'
  obtain ⟨e3, e4⟩ := sel_congr p p' B (memLp_settled hR hD hc t f).coeFn_toLp
  rw [e1, e2, settled, e3, e4]
  exact ⟨rfl, rfl⟩

lemma memLp_echoBranch (hc : 0 < c) (t : ℝ) (f : SquareIntegrable) (q q' : Space3) (B : Set Space3) :
    MemLp (echoBranch c t (momenta (flight hR hD hc t f)) q q') 2 (volume.restrict B) := by
  have m1 := memLp_sel B (memLp_momenta (Lp.memLp (flight hR hD hc t f))) q
  refine m1.congr_norm ((aestronglyMeasurable_energyPhase c t q' _).mul m1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [echoBranch, norm_mul, norm_energyPhase, one_mul]

variable {Λ : Type*} [TopologicalSpace Λ] [MeasurableSpace Λ] [OpensMeasurableSpace Λ] {ρ : Measure Λ} {F : Λ → SquareIntegrable}

omit hR hD in
/-- Overlap and weight of all total momenta together are finite. -/
lemma integrable_sel {G : Λ → SquareIntegrable} (hG : Continuous G) (hG2 : Integrable (fun P => ‖G P‖ ^ 2) ρ)
    (p p' : Space3) (B : Set Space3) :
    Integrable (fun P => selOverlap p p' B (G P)) ρ ∧ Integrable (fun P => selWeight p p' B (G P)) ρ := by
  obtain ⟨c1, c2⟩ := continuous_sel p p' B
  constructor
  · refine hG2.mono' (c1.comp hG).aestronglyMeasurable (ae_of_all _ fun P => ?_)
    linarith [norm_selOverlap_le p p' B (Lp.memLp (G P)), selWeight_le p p' B (G P)]
  · refine (hG2.const_mul 2).mono' (c2.comp hG).aestronglyMeasurable (ae_of_all _ fun P => ?_)
    rw [Real.norm_of_nonneg (selWeight_nonneg _ _ _ _)]
    exact selWeight_le p p' B (G P)

/-- Overlap and weight of all total momenta settle, also if each total momentum counts with a factor `q P`. -/
lemma tendsto_integral_sel (hc : 0 < c) (hF : Continuous F) {q : Λ → ℝ} (cq : Continuous q) (hq : ∀ P, 0 ≤ q P)
    (hF2 : Integrable (fun P => q P * ‖F P‖ ^ 2) ρ) (p p' : Space3) (B : Set Space3) :
    Tendsto (fun t => ∫ P, q P * selOverlap p p' B (settled hR hD hc t (F P)) ∂ρ) atTop
        (𝓝 (∫ P, q P * selOverlap p p' B (scatteringOperator hR hD (F P)) ∂ρ)) ∧
      Tendsto (fun t => ∫ P, q P * selWeight p p' B (settled hR hD hc t (F P)) ∂ρ) atTop
        (𝓝 (∫ P, q P * selWeight p p' B (scatteringOperator hR hD (F P)) ∂ρ)) := by
  obtain ⟨c1, c2⟩ := continuous_sel p p' B
  have cG : ∀ t, Continuous fun P => settled hR hD hc t (F P) := fun t => (continuous_settled hR hD hc t).comp hF
  have b1 : ∀ t P, ‖selOverlap p p' B (settled hR hD hc t (F P))‖ ≤ ‖F P‖ ^ 2 := fun t P => by
    have h1 := selWeight_le p p' B (settled hR hD hc t (F P))
    rw [norm_settled] at h1
    linarith [norm_selOverlap_le p p' B (Lp.memLp (settled hR hD hc t (F P)))]
  have b2 : ∀ t P, ‖selWeight p p' B (settled hR hD hc t (F P))‖ ≤ 2 * ‖F P‖ ^ 2 := fun t P => by
    have h1 := selWeight_le p p' B (settled hR hD hc t (F P))
    rw [norm_settled] at h1
    rwa [Real.norm_of_nonneg (selWeight_nonneg _ _ _ _)]
  constructor
  · refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun t =>
      ((Complex.continuous_ofReal.comp cq).mul (c1.comp (cG t))).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun P => ?_) hF2
      (ae_of_all _ fun P => ((c1.tendsto _).comp (tendsto_settled hR hD hc (F P))).const_mul _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq P)]
    exact mul_le_mul_of_nonneg_left (b1 t P) (hq P)
  · refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun t =>
      (cq.mul (c2.comp (cG t))).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun P => ?_) (hF2.const_mul 2)
      (ae_of_all _ fun P => ((c2.tendsto _).comp (tendsto_settled hR hD hc (F P))).const_mul _)
    rw [norm_mul, Real.norm_of_nonneg (hq P)]
    linarith [mul_le_mul_of_nonneg_left (b2 t P) (hq P)]

/-- **`S` settles after the collision**, whatever the correlation of total and relative momentum. -/
theorem tendsto_pairCHSH (hc : 0 < c) (hF : Continuous F) (hF2 : Integrable (fun P => ‖F P‖ ^ 2) ρ) (p p' : Space3)
    (B : Set Space3) (h0 : ∫ P, selWeight p p' B (scatteringOperator hR hD (F P)) ∂ρ ≠ 0) (a₀ a₁ b₀ b₁ : ℝ) :
    Tendsto (fun t => pairCHSH ρ c t (fun P => flight hR hD hc t (F P)) p p' B a₀ a₁ b₀ b₁) atTop
      (𝓝 (bellS (fringe (∫ P, selOverlap p p' B (scatteringOperator hR hD (F P)) ∂ρ)
        (∫ P, selWeight p p' B (scatteringOperator hR hD (F P)) ∂ρ)) a₀ a₁ b₀ b₁)) := by
  have cG : ∀ t, Continuous fun P => settled hR hD hc t (F P) := fun t => (continuous_settled hR hD hc t).comp hF
  obtain ⟨t1, t2⟩ := tendsto_integral_sel hR hD hc hF (q := fun _ => 1) continuous_const (fun _ => zero_le_one)
    (by simpa only [one_mul] using hF2) p p' B
  simp only [Complex.ofReal_one, one_mul] at t1 t2
  refine (tendsto_fringe_chsh t1 t2 h0 a₀ a₁ b₀ b₁).congr fun t => ?_
  have hO : Integrable (fun P => selOverlap p p' B (settled hR hD hc t (F P))) ρ :=
    (integrable_sel (cG t) (by simpa only [norm_settled] using hF2) p p' B).1
  have e : ∀ φA φB, labelCorr ρ (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
      (fun P => echoBranch c t (momenta (flight hR hD hc t (F P))) p p')
      (fun P => echoBranch c t (momenta (flight hR hD hc t (F P))) p' p) =
      fringe (∫ P, selOverlap p p' B (settled hR hD hc t (F P)) ∂ρ) (∫ P, selWeight p p' B (settled hR hD hc t (F P)) ∂ρ) φA φB := fun φA φB => by
    rw [labelCorr_splitter (fun P => memLp_echoBranch hR hD hc t (F P) p p' B) (fun P => memLp_echoBranch hR hD hc t (F P) p' p B)
      (by simpa only [(echo_eq_sel hR hD hc t _ p p' B).1] using hO)]
    simp only [(echo_eq_sel hR hD hc t _ p p' B).1, (echo_eq_sel hR hD hc t _ p p' B).2]
  rw [pairCHSH]
  simp only [e]

end Family

end LongTail

end PhyslibColdAtoms.Scattering
