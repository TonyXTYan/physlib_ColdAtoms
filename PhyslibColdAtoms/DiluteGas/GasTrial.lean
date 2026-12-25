/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.BoxLimit

/-!
# A wave of a whole gas with the energy of the coupling `4πħ²a/m`

## Overview

`N` atoms in a cube of side `L`, in the product wave

  `Ψ(x₁, …, x_N) = ∏ᵢ χ(xᵢ) ∏_{pairs} f(|xᵢ - xⱼ|)`,

with the wave `f` of `PairTrial` for each pair, and a wave `0 ≤ χ ≤ 1` of one atom that may vanish at the
walls. For a large gas the norm of `Ψ` is a very small number, so it is not enough to bound the energy and
the norm one after the other. Their quotient is bounded here, for any number of atoms.

## Idea

What atom `i` adds to the energy is at most a function of `xᵢ`, times the square of the wave `Ψᵢ` of the
other atoms alone. The atom itself has almost the whole cube to move in: whatever the others do, they take
at most the volume `(N-1) K₃` from it, with `K₃` the volume in which `f ≠ 1`. So

  `∫ h(xᵢ) |Ψᵢ|² ≤ (∫ h) / (∫ χ² - N K₃) ∫ |Ψ|²`,

and the norm drops out. This is how Dyson (1957) treats a gas of hard spheres.

## Key results

* `groupWave` : the wave of some of the atoms; `groupWave_insert` adds an atom.
* `remove_atom` : **the inequality above.**
* `gasWave_energy_le` : the energy of the product wave, for any number of atoms.

## References

* F. J. Dyson, Phys. Rev. 106, 20 (1957).
* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter Constants
open ManyAtoms (Pos partialD gradSq)
open Scattering (ShortRange Space3)
open scoped ENNReal Topology

variable {ι : Type*} [DecidableEq ι]

/-! ## A. The wave of a group of atoms -/

/-- The wave of the atoms in `A` alone: `∏ χ(xᵢ)` over the atoms and `∏ f(xᵢ - xⱼ)` over the pairs. -/
noncomputable def groupWave (S : ShortRange) (η : ℝ) (χ : Pos 3 → ℝ) (A : Finset ι) (X : ι → Pos 3) : ℝ :=
  (∏ i ∈ A, χ (X i)) * ∏ e ∈ A.sym2.filter (fun e => ¬ e.IsDiag), pairFactor S η X e

variable (S : ShortRange) {η : ℝ} {χ : Pos 3 → ℝ}

/-- One more atom. -/
lemma groupWave_insert {A : Finset ι} {i : ι} (hi : i ∉ A) (X : ι → Pos 3) :
    groupWave S η χ (insert i A) X =
      χ (X i) * (∏ j ∈ A, pairTrial S η (eucl (X i - X j))) * groupWave S η χ A X := by
  have h1 : (insert i A).sym2.filter (fun e => ¬ e.IsDiag) =
      A.image (fun j => s(i, j)) ∪ A.sym2.filter (fun e => ¬ e.IsDiag) := by
    ext e
    induction e with | _ a b
    simp only [mem_filter, mem_union, mem_image, mk_mem_sym2_iff, mem_insert, Sym2.mk_isDiag_iff,
      Sym2.eq_iff]
    constructor
    · rintro ⟨⟨ha | ha, hb | hb⟩, hab⟩
      · exact absurd (ha.trans hb.symm) hab
      · exact Or.inl ⟨b, hb, Or.inl ⟨ha.symm, rfl⟩⟩
      · exact Or.inl ⟨a, ha, Or.inr ⟨hb.symm, rfl⟩⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hab⟩
    · rintro (⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨ha, hb⟩, hab⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr hj⟩, fun h => hi (h ▸ hj)⟩
      · exact ⟨⟨Or.inr hj, Or.inl rfl⟩, fun h => hi (h ▸ hj)⟩
      · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab⟩
  have h2 : Disjoint (A.image fun j => s(i, j)) (A.sym2.filter fun e => ¬ e.IsDiag) := by
    refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.1 he
    exact hi (mk_mem_sym2_iff.1 (mem_filter.1 he').1).1
  rw [groupWave, groupWave, prod_insert hi, h1, prod_union h2,
    prod_image fun a _ b _ h => Sym2.congr_right.1 h]
  simp only [pairFactor_mk]
  ring

/-- The wave of a group does not depend on the position of any other atom. -/
lemma groupWave_update {A : Finset ι} {i : ι} (hi : i ∉ A) (X : ι → Pos 3) (y : Pos 3) :
    groupWave S η χ A (update X i y) = groupWave S η χ A X := by
  have h1 : ∀ j ∈ A, update X i y j = X j := fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  rw [groupWave, groupWave]
  congr 1
  · exact prod_congr rfl fun j hj => by rw [h1 j hj]
  · refine prod_congr rfl fun e he => ?_
    have h2 := (mem_filter.1 he).1
    induction e with | _ a b
    rw [mk_mem_sym2_iff] at h2
    rw [pairFactor_mk, pairFactor_mk, h1 a h2.1, h1 b h2.2]

/-- With an atom of the group at `y`. -/
lemma groupWave_insert_update {A : Finset ι} {i : ι} (hi : i ∉ A) (X : ι → Pos 3) (y : Pos 3) :
    groupWave S η χ (insert i A) (update X i y) =
      χ y * (∏ j ∈ A, pairTrial S η (eucl (y - X j))) * groupWave S η χ A X := by
  rw [groupWave_insert S hi, groupWave_update S hi, update_self]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]

lemma groupWave_empty (X : ι → Pos 3) : groupWave S η χ ∅ X = 1 := by simp [groupWave]

lemma groupWave_univ [Fintype ι] (X : ι → Pos 3) :
    groupWave S η χ univ X = (∏ i, χ (X i)) * jastrow S η X := by
  rw [groupWave, jastrow, pairs, sym2_univ]

lemma measurable_groupWave (hχ : Measurable χ) (A : Finset ι) : Measurable (groupWave S η χ A) := by
  refine (Finset.measurable_prod _ fun i _ => hχ.comp (measurable_pi_apply i)).mul
    (Finset.measurable_prod _ fun e _ => ?_)
  induction e with | _ i j
  exact (measurable_pairTrial' S).comp
    (continuous_eucl.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))

section Signs

variable (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
include hη hη4

omit [DecidableEq ι] in
/-- The factor of one atom in the field of others. -/
lemma others_mem (A : Finset ι) (Y : ι → Pos 3) (x : Pos 3) :
    0 ≤ ∏ j ∈ A, pairTrial S η (eucl (x - Y j)) ∧ ∏ j ∈ A, pairTrial S η (eucl (x - Y j)) ≤ 1 :=
  ⟨prod_nonneg fun _ _ => pairTrial_nonneg S hη hη4 _,
    prod_le_one₀ (fun _ _ => pairTrial_nonneg S hη hη4 _) fun _ _ => pairTrial_le_one S hη hη4 _⟩

omit hη hη4 [DecidableEq ι] in
include h0 h1 in
lemma prodWeight_mem (A : Finset ι) (X : ι → Pos 3) : 0 ≤ ∏ i ∈ A, χ (X i) ∧ ∏ i ∈ A, χ (X i) ≤ 1 :=
  ⟨prod_nonneg fun _ _ => h0 _, prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _⟩

/-! ## B. The room that is left for one atom -/

/-- The volume in which the wave of a pair differs from one, or slightly more. -/
noncomputable def pairVolume (S : ShortRange) (η : ℝ) : ℝ := 4 / 3 * Real.pi * (trialRange S η + 1) ^ 3

omit hη hη4 in
lemma pairVolume_nonneg : 0 ≤ pairVolume S η := by
  have := trialRange_nonneg S (η := η)
  unfold pairVolume; positivity

variable {ℓ : ℝ}

omit [DecidableEq ι] in
include hU h0 h1 in
/-- Whatever the atoms of `A` do, they take at most the volume `pairVolume` each from another atom. -/
lemma room_le {Λ : Set (Pos 3)} (hχ : IntegrableOn (fun x => χ x ^ 2) Λ) (A : Finset ι) (Y : ι → Pos 3) :
    ENNReal.ofReal ((∫ x in Λ, χ x ^ 2) - A.card * pairVolume S η) ≤
      ∫⁻ x in Λ, ENNReal.ofReal ((χ x * ∏ j ∈ A, pairTrial S η (eucl (x - Y j))) ^ 2) := by
  have hR := trialRange_nonneg S (η := η)
  have hK := pairVolume_nonneg S (η := η)
  set B : ι → Set (Pos 3) := fun j => {x | eucl (Y j - x) < trialRange S η + 1} with hB
  have hBm : ∀ j, MeasurableSet (B j) := fun j =>
    (isOpen_lt (continuous_eucl.comp (continuous_const.sub continuous_id)) continuous_const).measurableSet
  have hpt : ∀ x, ENNReal.ofReal (χ x ^ 2) ≤
      ENNReal.ofReal ((χ x * ∏ j ∈ A, pairTrial S η (eucl (x - Y j))) ^ 2) +
        ∑ j ∈ A, (B j).indicator 1 x := fun x => by
    have h2 : ∀ j, (0 : ℝ) ≤ (B j).indicator 1 x := fun j => Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have h3 : ∑ j ∈ A, (B j).indicator (1 : Pos 3 → ℝ≥0∞) x =
        ENNReal.ofReal (∑ j ∈ A, (B j).indicator (1 : Pos 3 → ℝ) x) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => h2 j]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : x ∈ B j <;> simp [h]
    rw [h3, ← ENNReal.ofReal_add (sq_nonneg _) (sum_nonneg fun j _ => h2 j)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := one_sub_sum_le_prod A (t := fun j => pairTrial S η (eucl (x - Y j)) ^ 2)
      (fun j _ => sq_nonneg _) fun j _ => pow_le_one₀ (pairTrial_nonneg S hη hη4 _)
        (pairTrial_le_one S hη hη4 _)
    have h5 : ∑ j ∈ A, (1 - pairTrial S η (eucl (x - Y j)) ^ 2) ≤
        ∑ j ∈ A, (B j).indicator (1 : Pos 3 → ℝ) x := by
      refine sum_le_sum fun j _ => ?_
      by_cases h : x ∈ B j
      · rw [Set.indicator_of_mem h, Pi.one_apply]
        linarith [sq_nonneg (pairTrial S η (eucl (x - Y j)))]
      · have h6 : trialRange S η + 1 ≤ eucl (x - Y j) := by
          rw [eucl_sub_comm]; exact not_lt.1 h
        rw [Set.indicator_of_notMem h, pairTrial_eq_one S hU hη hη4 (by linarith)]
        norm_num
    have h7 : χ x ^ 2 ≤ 1 := pow_le_one₀ (h0 x) (h1 x)
    have h8 : 0 ≤ ∑ j ∈ A, (B j).indicator (1 : Pos 3 → ℝ) x := sum_nonneg fun j _ => h2 j
    rw [mul_pow, ← prod_pow]
    have h9 := mul_le_mul_of_nonneg_left (h4.trans' (sub_le_sub_left h5 1)) (sq_nonneg (χ x))
    nlinarith [mul_le_mul_of_nonneg_right h7 h8]
  rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right,
    ofReal_integral_eq_lintegral_ofReal hχ (ae_of_all _ fun x => sq_nonneg _)]
  calc ∫⁻ x in Λ, ENNReal.ofReal (χ x ^ 2)
      ≤ ∫⁻ x in Λ, (ENNReal.ofReal ((χ x * ∏ j ∈ A, pairTrial S η (eucl (x - Y j))) ^ 2) +
          ∑ j ∈ A, (B j).indicator 1 x) := lintegral_mono hpt
    _ = (∫⁻ x in Λ, ENNReal.ofReal ((χ x * ∏ j ∈ A, pairTrial S η (eucl (x - Y j))) ^ 2)) +
          ∑ j ∈ A, ∫⁻ x in Λ, (B j).indicator 1 x := by
        rw [lintegral_add_right _ (Finset.measurable_sum _ fun j _ => measurable_one.indicator (hBm j)),
          lintegral_finsetSum _ fun j _ => measurable_one.indicator (hBm j)]
    _ ≤ _ := by
        refine add_le_add_right ?_ _
        have h2 : ∀ j ∈ A, ∫⁻ x in Λ, (B j).indicator 1 x ≤ ENNReal.ofReal (pairVolume S η) :=
          fun j _ => by
            refine (setLIntegral_le_lintegral _ _).trans ?_
            rw [lintegral_indicator_one (hBm j), hB, volume_eucl_lt (by linarith), pairVolume]
        refine (sum_le_sum h2).trans ?_
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

omit hη hη4 in
lemma volume_cube (ℓ : ℝ) (hℓ : 0 ≤ ℓ) : volume (cube ℓ) = ENNReal.ofReal (ℓ ^ 3) := by
  rw [cube, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_zero, prod_const, card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hℓ]

/-- The positions of all atoms in the cube, as a measure. -/
noncomputable abbrev boxVolume (ι : Type*) [Fintype ι] (ℓ : ℝ) : Measure (ι → Pos 3) :=
  Measure.pi fun _ : ι => volume.restrict (cube ℓ)

omit hη hη4 in
lemma boxVolume_eq (ι : Type*) [Fintype ι] (ℓ : ℝ) : boxVolume ι ℓ = volume.restrict (boxes ι ℓ) := by
  rw [boxVolume, boxes, volume_pi (α := fun _ : ι => Pos 3), Measure.restrict_pi_pi]

variable [Fintype ι]

include hU h0 h1 in
/-- **One atom is taken out of the wave.** A function `H` of the position of atom `i`, weighted with the
wave of the others, costs at most `K'/J` of the norm, where `K'` is its integral and `J` the room that the
others leave for the atom. All atoms are in `Λ`, which may be the whole space. -/
theorem remove_atom {Λ : Set (Pos 3)} (hχ : Continuous χ) (hχi : IntegrableOn (fun x => χ x ^ 2) Λ) {A : Finset ι} {i : ι} (hi : i ∉ A) {J K' : ℝ} (hJ : 0 < J)
    (hJA : J ≤ (∫ x in Λ, χ x ^ 2) - A.card * pairVolume S η) (hK' : 0 ≤ K')
    {F H : (ι → Pos 3) → ℝ≥0∞} (hF : Measurable F) (hH : Measurable H)
    (hFi : ∀ X y, F (update X i y) = F X)
    (hHi : ∀ X, ∫⁻ x in Λ, H (update X i x) ≤ ENNReal.ofReal K') :
    ∫⁻ X, H X * (F X * ENNReal.ofReal (groupWave S η χ A X ^ 2)) ∂(Measure.pi fun _ : ι => volume.restrict Λ) ≤
      ENNReal.ofReal (K' / J) *
        ∫⁻ X, F X * ENNReal.ofReal (groupWave S η χ (insert i A) X ^ 2) ∂(Measure.pi fun _ : ι => volume.restrict Λ) := by
  have hg : ∀ B : Finset ι, Measurable fun X => ENNReal.ofReal (groupWave S η χ B X ^ 2) := fun B =>
    ((measurable_groupWave S hχ.measurable B).pow_const 2).ennreal_ofReal
  have m0 : ∀ B : Finset ι, Measurable fun X => F X * ENNReal.ofReal (groupWave S η χ B X ^ 2) :=
    fun B => hF.mul (hg B)
  rw [← lintegral_const_mul _ (m0 _)]
  refine lintegral_le_of_lmarginal_le {i} (hH.mul (m0 _)) ((m0 _).const_mul _)
    fun X => ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  simp only [hFi, groupWave_update S hi, groupWave_insert_update S hi]
  set q := F X * ENNReal.ofReal (groupWave S η χ A X ^ 2) with hq
  have m1 : Measurable fun x => ENNReal.ofReal ((χ x * ∏ j ∈ A, pairTrial S η (eucl (x - X j))) ^ 2) := by
    refine ((hχ.measurable.mul (Finset.measurable_prod _ fun j _ => ?_)).pow_const 2).ennreal_ofReal
    exact (measurable_pairTrial' S).comp (continuous_eucl.comp (continuous_id.sub continuous_const)).measurable
  have e1 : ∀ x, ENNReal.ofReal (K' / J) * (F X * ENNReal.ofReal
      ((χ x * (∏ j ∈ A, pairTrial S η (eucl (x - X j))) * groupWave S η χ A X) ^ 2)) =
      ENNReal.ofReal (K' / J) * q * ENNReal.ofReal
        ((χ x * ∏ j ∈ A, pairTrial S η (eucl (x - X j))) ^ 2) := fun x => by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), hq]
    ring
  simp only [e1]
  have m2 : Measurable fun x => H (update X i x) := hH.comp (measurable_update X)
  rw [lintegral_const_mul _ m1, lintegral_mul_const _ m2]
  calc (∫⁻ x in Λ, H (update X i x)) * q ≤ ENNReal.ofReal K' * q := mul_le_mul_left (hHi X) q
    _ = ENNReal.ofReal (K' / J) * q * ENNReal.ofReal J := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hJ.ne']
    _ ≤ _ := mul_le_mul_right ((ENNReal.ofReal_le_ofReal hJA).trans
        (room_le S hU hη hη4 h0 h1 hχi A X)) _

end Signs

/-! ## C. The gradient of a product -/

lemma partialD_ofReal {w : Pos 3 → ℝ} {x : Pos 3} (hw : DifferentiableAt ℝ w x) (a : Fin 3) :
    partialD a (fun y => (w y : ℂ)) x = ((fderiv ℝ w x (Pi.single a 1) : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x hw.hasFDerivAt).fderiv
  rw [partialD]
  exact congrArg (fun L : Pos 3 →L[ℝ] ℂ => L (Pi.single a 1)) h

lemma continuous_gradSq_ofReal {w : Pos 3 → ℝ} (hw : ContDiff ℝ 1 w) :
    Continuous (gradSq fun y => (w y : ℂ)) := by
  have h : gradSq (fun y => (w y : ℂ)) = fun x => ∑ a, ‖fderiv ℝ w x (Pi.single a 1)‖ ^ 2 := by
    ext x
    refine sum_congr rfl fun a _ => ?_
    rw [partialD_ofReal (hw.differentiable one_ne_zero x), Complex.norm_real]
  rw [h]
  refine continuous_finsetSum _ fun a _ => Continuous.pow (Continuous.norm ?_) 2
  exact (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The gradient of `χ v g`, with the two terms of the product rule parted at the price `δ`. -/
lemma gradSq_mul_le {u v : Pos 3 → ℝ} {x : Pos 3} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (hu2 : u x ^ 2 ≤ 1) (hv2 : v x ^ 2 ≤ 1) (g : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    gradSq (fun y => ((u y * v y * g : ℝ) : ℂ)) x ≤
      g ^ 2 * ((1 + δ⁻¹) * gradSq (fun y => (u y : ℂ)) x + (1 + δ) * gradSq (fun y => (v y : ℂ)) x) := by
  have huv : HasFDerivAt (fun y => u y * v y * g) (g • (u x • fderiv ℝ v x + v x • fderiv ℝ u x)) x :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).mul_const g
  simp only [gradSq]
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [partialD_ofReal huv.differentiableAt, partialD_ofReal hu, partialD_ofReal hv, huv.fderiv]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
  set p := fderiv ℝ u x (Pi.single a 1)
  set q := fderiv ℝ v x (Pi.single a 1)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg g)
  have h1 : (u x * q + v x * p) ^ 2 ≤ (1 + δ⁻¹) * (v x * p) ^ 2 + (1 + δ) * (u x * q) ^ 2 := by
    have h2 : 0 ≤ (δ * (u x * q) - v x * p) ^ 2 * δ⁻¹ := by positivity
    have h3 : (δ * (u x * q) - v x * p) ^ 2 * δ⁻¹ =
        δ * (u x * q) ^ 2 - 2 * (u x * q) * (v x * p) + δ⁻¹ * (v x * p) ^ 2 := by
      field_simp
      ring
    nlinarith
  refine h1.trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hv2
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hu2

/-! ## D. The energy of the whole gas -/

section Gas

variable [Fintype ι] (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hχ : ContDiff ℝ 1 χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)

/-- **The wave of the gas**: `∏ᵢ χ(xᵢ) ∏_{pairs} f(|xᵢ - xⱼ|)`. -/
noncomputable def gasWave (S : ShortRange) (η : ℝ) (χ : Pos 3 → ℝ) (X : ι → Pos 3) : ℂ :=
  ((∏ i, χ (X i)) * jastrow S η X : ℝ)

lemma gasWave_eq (X : ι → Pos 3) : gasWave S η χ X = (groupWave S η χ univ X : ℂ) := by
  rw [gasWave, groupWave_univ]

/-- Exchanging atoms changes nothing. -/
theorem gasWave_symm (σ : Equiv.Perm ι) (X : ι → Pos 3) : gasWave S η χ (X ∘ σ) = gasWave S η χ X := by
  rw [gasWave, gasWave, jastrow_symm]
  congr 2
  exact Equiv.prod_comp σ fun i => χ (X i)

include hU hη hη4 hχ in
theorem isWave_gasWave : IsWave S (gasWave (ι := ι) S η χ) where
  contDiff := by
    refine Complex.ofRealCLM.contDiff.comp (ContDiff.mul (contDiff_prod fun i _ => ?_)
      (contDiff_jastrow S hU hη hη4))
    exact hχ.comp (contDiff_apply ℝ (fun _ : ι => Pos 3) i)
  core X i j hij h := by
    have h2 := jastrow_le S hη hη4 X hij
    rw [pairTrial_eq_zero S (eucl_nonneg _) h] at h2
    rw [gasWave, le_antisymm h2 (jastrow_nonneg S hη hη4 X), mul_zero, Complex.ofReal_zero]

/-- The energy density of a pair, `|f'|² + U f²`. -/
noncomputable def pairDensity (S : ShortRange) (η r : ℝ) : ℝ :=
  pairTrialSlope S η r ^ 2 + S.U r * pairTrial S η r ^ 2

include hU hη hη4 hχ h0 h1 in
/-- **The energy density of one atom** is a function of its position, times the square of the wave of the
other atoms alone. -/
lemma atomDensity_gasWave_le {δ : ℝ} (hδ : 0 < δ) (i : ι) (X : ι → Pos 3) :
    atomDensity S (gasWave S η χ) i X ≤ groupWave S η χ (univ.erase i) X ^ 2 *
      ((1 + δ⁻¹) * gradSq (fun y => (χ y : ℂ)) (X i) +
        (1 + δ) * (∑ j ∈ univ.erase i, pairDensity S η (eucl (X i - X j)) +
          ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
            |pairTrialSlope S η (eucl (X i - X j))| * |pairTrialSlope S η (eucl (X i - X k))|)) := by
  set s : ι → ℝ := fun j => |pairTrialSlope S η (eucl (X i - X j))| with hs
  set g := groupWave S η χ (univ.erase i) X with hg
  set v : Pos 3 → ℝ := fun y => ∏ j ∈ univ.erase i, pairTrial S η (eucl (y - X j)) with hv
  have hv01 : ∀ y, 0 ≤ v y ∧ v y ≤ 1 := fun y => others_mem S hη hη4 _ X y
  have hvd : ContDiff ℝ 1 v := contDiff_prod fun j _ =>
    (contDiff_pairTrial S hU hη hη4).comp (contDiff_id.sub contDiff_const)
  have e1 : ∀ y, gasWave S η χ (update X i y) = ((χ y * v y * g : ℝ) : ℂ) := fun y => by
    rw [gasWave_eq, ← groupWave_insert_update S (notMem_erase i univ), insert_erase (mem_univ i)]
  have e2 : gasWave S η χ X = ((χ (X i) * v (X i) * g : ℝ) : ℂ) := by rw [← e1, update_eq_self]
  -- kinetic part
  have h2 : gradAt i (gasWave S η χ) X ≤ g ^ 2 * ((1 + δ⁻¹) * gradSq (fun y => (χ y : ℂ)) (X i) +
      (1 + δ) * (∑ j ∈ univ.erase i, s j) ^ 2) := by
    rw [gradAt]
    simp only [e1]
    refine (gradSq_mul_le (hχ.differentiable one_ne_zero _) (hvd.differentiable one_ne_zero _)
      (pow_le_one₀ (h0 _) (h1 _)) (pow_le_one₀ (hv01 _).1 (hv01 _).2) g hδ).trans ?_
    have h3 := gradSq_prod_le S hU hη hη4 (univ.erase i) X zero_le_one le_rfl (X i)
    simp only [one_mul] at h3
    gcongr
  have h3 : (∑ j ∈ univ.erase i, s j) ^ 2 = ∑ j ∈ univ.erase i, s j ^ 2 +
      ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, s j * s k := by
    rw [sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_sum_erase _ _ hj, sq]
  -- potential part
  have h4 : ∀ j ∈ univ.erase i, 0 ≤ S.U (eucl (X i - X j)) * pairTrial S η (eucl (X i - X j)) ^ 2 ∧
      S.U (eucl (X i - X j)) * ‖gasWave S η χ X‖ ^ 2 ≤
        g ^ 2 * (S.U (eucl (X i - X j)) * pairTrial S η (eucl (X i - X j)) ^ 2) := fun j hj => by
    have h5 : v (X i) ≤ pairTrial S η (eucl (X i - X j)) := by
      rw [hv]
      simp only
      rw [← mul_prod_erase _ _ hj]
      exact mul_le_of_le_one_right (pairTrial_nonneg S hη hη4 _) (others_mem S hη hη4 _ X _).2
    have h6 : (χ (X i) * v (X i)) ^ 2 ≤ pairTrial S η (eucl (X i - X j)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (h0 _) (hv01 _).1)
        ((mul_le_of_le_one_left (hv01 _).1 (h1 _)).trans h5) 2
    rw [e2, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    rcases lt_or_ge (eucl (X i - X j)) S.core with h | h
    · rw [pairTrial_eq_zero S (eucl_nonneg _) h] at h6 ⊢
      have h7 : (χ (X i) * v (X i)) ^ 2 = 0 := le_antisymm (by simpa using h6) (sq_nonneg _)
      rw [h7]; simp
    · have h8 := hU _ h
      refine ⟨by positivity, ?_⟩
      calc S.U (eucl (X i - X j)) * ((χ (X i) * v (X i)) ^ 2 * g ^ 2)
          = g ^ 2 * (S.U (eucl (X i - X j)) * (χ (X i) * v (X i)) ^ 2) := by ring
        _ ≤ _ := by gcongr
  have h5 : ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖gasWave S η χ X‖ ^ 2 ≤
      g ^ 2 * ((1 + δ) * ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) *
        pairTrial S η (eucl (X i - X j)) ^ 2) := by
    refine (sum_le_sum fun j hj => (h4 j hj).2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sum_nonneg fun j hj => (h4 j hj).1)
      (by linarith)) (sq_nonneg g)
  rw [atomDensity]
  refine (add_le_add h2 h5).trans (le_of_eq ?_)
  have h6 : ∑ j ∈ univ.erase i, pairDensity S η (eucl (X i - X j)) = ∑ j ∈ univ.erase i, s j ^ 2 +
      ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * pairTrial S η (eucl (X i - X j)) ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [pairDensity, hs]; simp only [sq_abs]
  rw [h3, h6]
  ring

variable {ℓ : ℝ}

/-- The energy per atom of the gas wave in units of `ħ²/2m`, for `N` atoms with the room `J`. The first
term is the price `D` of the walls, the second the pairs, the third three atoms close together. -/
noncomputable def gasPrice (S : ShortRange) (η δ D J N : ℝ) : ℝ :=
  (1 + δ⁻¹) * (D / J) + (1 + δ) * (N * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J) +
    N ^ 2 * (slopeMass S η / J) ^ 2)

include hU hη hη4 hχ h0 h1 in
/-- One atom, integrated over the positions of all. -/
lemma lintegral_atomDensity_le {δ J : ℝ} (hδ : 0 < δ) (hJ : 0 < J)
    (hJN : J ≤ (∫ x in cube ℓ, χ x ^ 2) - Fintype.card ι * pairVolume S η) (i : ι) :
    ∫⁻ X, ENNReal.ofReal (atomDensity S (gasWave S η χ) i X) ∂boxVolume ι ℓ ≤
      ENNReal.ofReal (gasPrice S η δ (∫ x in cube ℓ, gradSq (fun y => (χ y : ℂ)) x) J (Fintype.card ι)) *
        ∫⁻ X, ENNReal.ofReal (groupWave S η χ univ X ^ 2) ∂boxVolume ι ℓ := by
  classical
  set D := ∫ x in cube ℓ, gradSq (fun y => (χ y : ℂ)) x with hD
  set P := 4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) with hP
  set K := slopeMass S η with hKdef
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set Z := ∫⁻ X, ENNReal.ofReal (groupWave S η χ univ X ^ 2) ∂boxVolume ι ℓ with hZ
  have ha := scatteringLength_nonneg S hU
  have hP0 : 0 ≤ P := by positivity
  have hK0 : 0 ≤ K := slopeMass_nonneg S hU hη4
  have hV := pairVolume_nonneg S (η := η)
  have hgr : Continuous (gradSq fun y => (χ y : ℂ)) := continuous_gradSq_ofReal hχ
  have hg0 : ∀ x, 0 ≤ gradSq (fun y => (χ y : ℂ)) x := fun x => sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ D := integral_nonneg fun x => hg0 x
  have hJA : ∀ A : Finset ι, J ≤ (∫ x in cube ℓ, χ x ^ 2) - A.card * pairVolume S η := fun A => by
    refine hJN.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ hV) _)
    exact Nat.cast_le.2 (card_le_univ A)
  have hχi : IntegrableOn (fun x => χ x ^ 2) (cube ℓ) :=
    (hχ.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cube
  -- measurability
  set q : (ι → Pos 3) → ℝ≥0∞ := fun X => ENNReal.ofReal (groupWave S η χ (univ.erase i) X ^ 2) with hq
  have mq : Measurable q := ((measurable_groupWave S hχ.continuous.measurable _).pow_const 2).ennreal_ofReal
  have md : ∀ j k : ι, Measurable fun X : ι → Pos 3 => eucl (X j - X k) := fun j k =>
    continuous_eucl.measurable.comp ((measurable_pi_apply j).sub (measurable_pi_apply k))
  have me2 : Measurable (pairDensity S η) := ((measurable_pairTrialSlope S).pow_const 2).add
    (S.boundedBy.meas.mul ((measurable_pairTrial' S).pow_const 2))
  have ms2 : Measurable fun r => |pairTrialSlope S η r| := (measurable_pairTrialSlope S).norm
  set W : (ι → Pos 3) → ℝ≥0∞ := fun X => ENNReal.ofReal (gradSq (fun y => (χ y : ℂ)) (X i)) with hW
  set E : ι → (ι → Pos 3) → ℝ≥0∞ := fun j X => ENNReal.ofReal (pairDensity S η (eucl (X i - X j))) with hE
  set s : ι → (ι → Pos 3) → ℝ≥0∞ := fun j X => ENNReal.ofReal |pairTrialSlope S η (eucl (X i - X j))|
    with hs
  have mW : Measurable W := (hgr.measurable.comp (measurable_pi_apply i)).ennreal_ofReal
  have mE : ∀ j, Measurable (E j) := fun j => (me2.comp (md i j)).ennreal_ofReal
  have ms : ∀ j, Measurable (s j) := fun j => (ms2.comp (md i j)).ennreal_ofReal
  -- the integral of a function of the distance, over one atom
  have hdist : ∀ (h : ℝ → ℝ) (C : ℝ), ∫⁻ x : Pos 3, ENNReal.ofReal (h (eucl x)) ≤ ENNReal.ofReal C →
      ∀ z : Pos 3, ∫⁻ x in cube ℓ, ENNReal.ofReal (h (eucl (x - z))) ≤ ENNReal.ofReal C := fun h C hC z => by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rwa [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (h (eucl x))) z]
  have hins : insert i (univ.erase i) = (univ : Finset ι) := insert_erase (mem_univ i)
  -- the three kinds of terms
  have t1 : ∫⁻ X, W X * q X ∂boxVolume ι ℓ ≤ ENNReal.ofReal (D / J) * Z := by
    have h := remove_atom S hU hη hη4 h0 h1 (Λ := cube ℓ) hχ.continuous hχi (notMem_erase i univ) hJ (hJA _) hD0
      (F := fun _ => 1) (H := W) measurable_const mW (fun _ _ => rfl) fun X => by
        simp only [hW, update_self]
        rw [hD, ofReal_integral_eq_lintegral_ofReal
          (hgr.continuousOn.integrableOn_compact isCompact_cube) (ae_of_all _ hg0)]
    simpa only [one_mul, hins] using h
  have t2 : ∀ j ∈ univ.erase i, ∫⁻ X, E j X * q X ∂boxVolume ι ℓ ≤ ENNReal.ofReal (P / J) * Z :=
    fun j hj => by
      have h := remove_atom S hU hη hη4 h0 h1 (Λ := cube ℓ) hχ.continuous hχi (notMem_erase i univ) hJ (hJA _) hP0
        (F := fun _ => 1) (H := E j) measurable_const (mE j) (fun _ _ => rfl) fun X => by
          simp only [hE, update_self, update_of_ne (ne_of_mem_erase hj)]
          exact hdist (pairDensity S η) P (lintegral_pairTrial_le S hU hη hη4) (X j)
      simpa only [one_mul, hins] using h
  have t3 : ∀ j ∈ univ.erase i, ∀ k ∈ (univ.erase i).erase j,
      ∫⁻ X, s j X * (s k X * q X) ∂boxVolume ι ℓ ≤ ENNReal.ofReal ((K / J) ^ 2) * Z := fun j hj k hk => by
    have hij := ne_of_mem_erase hj
    have hkj := ne_of_mem_erase hk
    have hki := ne_of_mem_erase (mem_of_mem_erase hk)
    -- the wave of the others is at most the wave without `j`
    have h2 : ∀ X, q X ≤ ENNReal.ofReal (groupWave S η χ ((univ.erase i).erase j) X ^ 2) := fun X => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := groupWave_insert S (η := η) (χ := χ) (notMem_erase j (univ.erase i)) X
      rw [insert_erase hj] at h3
      have h4 := others_mem S hη hη4 ((univ.erase i).erase j) X (X j)
      rw [h3, mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (mul_nonneg (h0 _) h4.1) ?_)
      exact (mul_le_of_le_one_left h4.1 (h1 _)).trans h4.2
    have h5 := remove_atom S hU hη hη4 h0 h1 (Λ := cube ℓ) hχ.continuous hχi
      (notMem_erase j (univ.erase i)) hJ (hJA _) hK0 (F := s k) (H := s j) (ms k) (ms j)
      (fun X y => by simp only [hs, update_of_ne hij.symm, update_of_ne hkj]) fun X => by
        simp only [hs, update_self, update_of_ne hij.symm]
        simp only [eucl_sub_comm (X i)]
        exact hdist (fun r => |pairTrialSlope S η r|) K (lintegral_slope_le S hU hη hη4) (X i)
    rw [insert_erase hj] at h5
    have h6 := remove_atom S hU hη hη4 h0 h1 (Λ := cube ℓ) hχ.continuous hχi (notMem_erase i univ) hJ (hJA _) hK0
      (F := fun _ => 1) (H := s k) measurable_const (ms k) (fun _ _ => rfl) fun X => by
        simp only [hs, update_self, update_of_ne hki]
        exact hdist (fun r => |pairTrialSlope S η r|) K (lintegral_slope_le S hU hη hη4) (X k)
    simp only [one_mul, hins] at h6
    calc ∫⁻ X, s j X * (s k X * q X) ∂boxVolume ι ℓ
        ≤ ∫⁻ X, s j X * (s k X * ENNReal.ofReal (groupWave S η χ ((univ.erase i).erase j) X ^ 2))
            ∂boxVolume ι ℓ := lintegral_mono fun X => by gcongr; exact h2 X
      _ ≤ ENNReal.ofReal (K / J) * (ENNReal.ofReal (K / J) * Z) := h5.trans (by gcongr)
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), sq]
  -- all together
  have h1δ : 0 ≤ 1 + δ⁻¹ := by positivity
  have h2δ : 0 ≤ 1 + δ := by positivity
  have hpd : ∀ (j : ι) (X : ι → Pos 3), 0 ≤ pairDensity S η (eucl (X i - X j)) := fun j X =>
    pairDensity_nonneg S hU (η := η) (eucl_nonneg _)
  calc ∫⁻ X, ENNReal.ofReal (atomDensity S (gasWave S η χ) i X) ∂boxVolume ι ℓ
      ≤ ∫⁻ X, (ENNReal.ofReal (1 + δ⁻¹) * (W X * q X) + ENNReal.ofReal (1 + δ) *
          (∑ j ∈ univ.erase i, E j X * q X + ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
            s j X * (s k X * q X))) ∂boxVolume ι ℓ := by
        refine lintegral_mono fun X => ?_
        refine (ENNReal.ofReal_le_ofReal (atomDensity_gasWave_le S hU hη hη4 hχ h0 h1 hδ i X)).trans
          (le_of_eq ?_)
        have hs1 : 0 ≤ ∑ j ∈ univ.erase i, pairDensity S η (eucl (X i - X j)) :=
          sum_nonneg fun j _ => hpd j X
        have hs2 : ∀ j, 0 ≤ ∑ k ∈ (univ.erase i).erase j, |pairTrialSlope S η (eucl (X i - X j))| *
            |pairTrialSlope S η (eucl (X i - X k))| := fun j => sum_nonneg fun k _ => by positivity
        have hs3 := sum_nonneg fun j (_ : j ∈ univ.erase i) => hs2 j
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_add (mul_nonneg h1δ (hg0 _))
          (mul_nonneg h2δ (add_nonneg hs1 hs3)), ENNReal.ofReal_mul h1δ, ENNReal.ofReal_mul h2δ,
          ENNReal.ofReal_add hs1 hs3, ENNReal.ofReal_sum_of_nonneg fun j _ => hpd j X,
          ENNReal.ofReal_sum_of_nonneg fun j _ => hs2 j]
        have e1 : ∀ j ∈ univ.erase i, ENNReal.ofReal (∑ k ∈ (univ.erase i).erase j,
            |pairTrialSlope S η (eucl (X i - X j))| * |pairTrialSlope S η (eucl (X i - X k))|) =
            ∑ k ∈ (univ.erase i).erase j, s j X * s k X := fun j _ => by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
          exact sum_congr rfl fun k _ => ENNReal.ofReal_mul (abs_nonneg _)
        rw [sum_congr rfl e1]
        simp only [← mul_assoc, ← sum_mul]
        simp only [hq, hW, hE]
        ring
    _ = ENNReal.ofReal (1 + δ⁻¹) * ∫⁻ X, W X * q X ∂boxVolume ι ℓ + ENNReal.ofReal (1 + δ) *
          (∑ j ∈ univ.erase i, ∫⁻ X, E j X * q X ∂boxVolume ι ℓ +
            ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
              ∫⁻ X, s j X * (s k X * q X) ∂boxVolume ι ℓ) := by
        have m1 : Measurable fun X => W X * q X := mW.mul mq
        have m2 : ∀ j, Measurable fun X => E j X * q X := fun j => (mE j).mul mq
        have m3 : ∀ j k, Measurable fun X => s j X * (s k X * q X) := fun j k =>
          (ms j).mul ((ms k).mul mq)
        have m4 : Measurable fun X => ∑ j ∈ univ.erase i, E j X * q X :=
          Finset.measurable_sum _ fun j _ => m2 j
        have m5 : ∀ j, Measurable fun X => ∑ k ∈ (univ.erase i).erase j, s j X * (s k X * q X) := fun j =>
          Finset.measurable_sum _ fun k _ => m3 j k
        have m6 : Measurable fun X => ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
            s j X * (s k X * q X) := Finset.measurable_sum _ fun j _ => m5 j
        have m7 : Measurable fun X => ∑ j ∈ univ.erase i, E j X * q X +
            ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, s j X * (s k X * q X) := m4.add m6
        rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1,
          lintegral_const_mul _ m7, lintegral_add_left m4, lintegral_finsetSum _ fun j _ => m2 j,
          lintegral_finsetSum _ fun j _ => m5 j]
        congr 3
        exact sum_congr rfl fun j _ => lintegral_finsetSum _ fun k _ => m3 j k
    _ ≤ ENNReal.ofReal (1 + δ⁻¹) * (ENNReal.ofReal (D / J) * Z) + ENNReal.ofReal (1 + δ) *
          (∑ _j : ι, ENNReal.ofReal (P / J) * Z +
            ∑ _j : ι, ∑ _k : ι, ENNReal.ofReal ((K / J) ^ 2) * Z) := by
        refine add_le_add (mul_le_mul_right t1 _) (mul_le_mul_right (add_le_add ?_ ?_) _)
        · exact (sum_le_sum t2).trans (sum_le_sum_of_subset (subset_univ _))
        · refine (sum_le_sum fun j hj => (sum_le_sum (t3 j hj)).trans
            (sum_le_sum_of_subset (subset_univ _))).trans (sum_le_sum_of_subset (subset_univ _))
    _ = _ := by
        have hN0 : 0 ≤ N := Nat.cast_nonneg _
        have hc : (Fintype.card ι : ℝ≥0∞) = ENNReal.ofReal N := (ENNReal.ofReal_natCast _).symm
        simp only [sum_const, card_univ, nsmul_eq_mul, hc]
        have hp1 : 0 ≤ N * (P / J) := by positivity
        have hp2 : 0 ≤ N ^ 2 * (K / J) ^ 2 := by positivity
        rw [gasPrice, ENNReal.ofReal_add (mul_nonneg h1δ (div_nonneg hD0 hJ.le))
          (mul_nonneg h2δ (add_nonneg hp1 hp2)), ENNReal.ofReal_mul h1δ, ENNReal.ofReal_mul h2δ,
          ENNReal.ofReal_add hp1 hp2, ENNReal.ofReal_mul hN0, ENNReal.ofReal_mul (sq_nonneg N),
          ENNReal.ofReal_pow hN0]
        ring

include hU hη hη4 hχ h0 h1 in
/-- The wave of a gas that has room in the cube is not zero. -/
theorem gasWave_norm_pos {J : ℝ} (hJ : 0 < J)
    (hJN : J ≤ (∫ x in cube ℓ, χ x ^ 2) - Fintype.card ι * pairVolume S η) (hℓ : 0 < ℓ) :
    0 < ∫ X in boxes ι ℓ, ‖gasWave S η χ X‖ ^ 2 := by
  have hV := pairVolume_nonneg S (η := η)
  have hχi : IntegrableOn (fun x => χ x ^ 2) (cube ℓ) :=
    (hχ.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cube
  have hvol : ∫⁻ _ in cube ℓ, (1 : ℝ≥0∞) = ENNReal.ofReal (ℓ ^ 3) := by
    rw [lintegral_one, Measure.restrict_apply_univ, volume_cube ℓ hℓ.le]
  have h2 : ∀ A : Finset ι, ∫⁻ X, ENNReal.ofReal (groupWave S η χ A X ^ 2) ∂boxVolume ι ℓ ≠ 0 := fun A => by
    induction A using Finset.induction_on with
    | empty =>
      simp only [groupWave_empty, one_pow, ENNReal.ofReal_one]
      rw [lintegral_one, boxVolume, Measure.pi_univ]
      refine prod_ne_zero_iff.2 fun i _ => ?_
      rw [Measure.restrict_apply_univ, volume_cube ℓ hℓ.le]
      simpa using pow_pos hℓ 3
    | insert i A hi ih =>
      intro h3
      have h4 := remove_atom S hU hη hη4 h0 h1 (Λ := cube ℓ) hχ.continuous hχi hi hJ
        (hJN.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ A) hV) _))
        (by positivity : 0 ≤ ℓ ^ 3) (F := fun _ => 1) (H := fun _ => 1) measurable_const measurable_const
        (fun _ _ => rfl) fun X => hvol.le
      simp only [one_mul] at h4
      rw [h3, mul_zero] at h4
      exact ih (le_antisymm h4 zero_le)
  have hc : Continuous fun X : ι → Pos 3 => ‖gasWave S η χ X‖ ^ 2 :=
    (isWave_gasWave S hU hη hη4 hχ).contDiff.continuous.norm.pow 2
  have h3 := h2 univ
  rw [boxVolume_eq] at h3
  have h4 : ∀ X : ι → Pos 3, ENNReal.ofReal (groupWave S η χ univ X ^ 2) =
      ENNReal.ofReal (‖gasWave S η χ X‖ ^ 2) := fun X => by
    rw [gasWave_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [h4] at h3
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_boxes hc) (ae_of_all _ fun X => sq_nonneg _)] at h3
  exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h3)

include hU hη hη4 hχ h0 h1 in
/-- **The energy of the wave of the gas**, for any number `N` of atoms that leave room in the cube: at most
`N` times `gasPrice`, in units of `ħ²/2m`, times its norm. -/
theorem gasWave_energy_le {m δ J : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hJ : 0 < J)
    (hJN : J ≤ (∫ x in cube ℓ, χ x ^ 2) - Fintype.card ι * pairVolume S η) :
    boxEnergy m S ℓ (gasWave (ι := ι) S η χ) ≤ ℏ ^ 2 / (2 * m) * (Fintype.card ι *
      gasPrice S η δ (∫ x in cube ℓ, gradSq (fun y => (χ y : ℂ)) x) J (Fintype.card ι)) *
        ∫ X in boxes ι ℓ, ‖gasWave S η χ X‖ ^ 2 := by
  have hw := isWave_gasWave (ι := ι) S hU hη hη4 hχ
  have ha := scatteringLength_nonneg S hU
  set D := ∫ x in cube ℓ, gradSq (fun y => (χ y : ℂ)) x with hD
  have hD0 : 0 ≤ D := integral_nonneg fun x => sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ gasPrice S η δ D J (Fintype.card ι) := by unfold gasPrice; positivity
  have hc : Continuous fun X : ι → Pos 3 => ‖gasWave S η χ X‖ ^ 2 := hw.contDiff.continuous.norm.pow 2
  have hZ : 0 ≤ ∫ X in boxes ι ℓ, ‖gasWave S η χ X‖ ^ 2 := integral_nonneg fun X => sq_nonneg _
  have h2 : ∀ i, ∫ X in boxes ι ℓ, atomDensity S (gasWave S η χ) i X ≤
      gasPrice S η δ D J (Fintype.card ι) * ∫ X in boxes ι ℓ, ‖gasWave S η χ X‖ ^ 2 := fun i => by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp hZ), ENNReal.ofReal_mul hp,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_atomDensity hw i)
        (ae_of_all _ fun X => (gradAt_nonneg _ i X).trans (atomDensity_ge hU hw i X)),
      ofReal_integral_eq_lintegral_ofReal (integrableOn_boxes hc) (ae_of_all _ fun X => sq_nonneg _),
      ← boxVolume_eq]
    refine (lintegral_atomDensity_le S hU hη hη4 hχ h0 h1 hδ hJ hJN i).trans_eq ?_
    congr 1
    refine lintegral_congr fun X => ?_
    rw [gasWave_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [boxEnergy_eq m hw, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_finsetSum _ fun i _ => integrableOn_atomDensity hw i]
  refine (sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end Gas

end PhyslibColdAtoms.DiluteGas
