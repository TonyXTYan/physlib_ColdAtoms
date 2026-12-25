/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FlightSize
import PhyslibColdAtoms.Scattering.OutcomeOperators
import PhyslibColdAtoms.Scattering.SquareLoss

/-!
# What one atom's outcome says, long after the collision

## Overview

The pair starts as `f`. Its first atom has the outcome `+1` or `-1`. The pair that starts as `q`, the matrix `readout` of the first atom applied to `f`, ends close to the pair `f` with this sign, up to what `q` lacks
in length. So for an atom with only the two states, `q` stands for the outcome of the first atom, and it doesn't depend on the laser phase of the second atom.

## Key results

* `tendsto_outcome_first`, `tendsto_outcome_second` : **the outcome of one atom comes from a start that depends on its own laser phase only.**
* `tendsto_outside` : no pairs leave the selected momenta.
* `model_chsh_eq` : **`S` of the model is that of four vectors**, two for each atom.

## Hypotheses

Those of `AtomPlaces`, in the limit of long flights.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. Hermitian matrices -/

/-- The outcome as a number. -/
def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

lemma sign_mul_self (i : Fin 2) : sign i * sign i = 1 := by fin_cases i <;> simp [sign]

section Matrices

variable {w : Fin 2 → Fin 2 → Space3 → ℂ} (hw : ∀ m n, Tame (w m n)) (sym : ∀ m n κ, conj (w m n κ) = w n m κ)
include hw sym

lemma inner_matFirst (f g : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : ∑ m, ⟪matFirst w f m, g m⟫_ℂ = ∑ m, ⟪f m, matFirst w g m⟫_ℂ := by
  simp only [matFirst, sum_inner, inner_sum, inner_mult_left ((hw _ _).comp measurable_both.1), sym, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]; ring

lemma inner_matSecond (f g : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : ∑ m, ⟪matSecond w f m, g m⟫_ℂ = ∑ m, ⟪f m, matSecond w g m⟫_ℂ := by
  simp only [matSecond, sum_inner, inner_sum, inner_mult_left ((hw _ _).comp measurable_both.2), sym, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]; ring

end Matrices

lemma matFirst_add (w : Fin 2 → Fin 2 → Space3 → ℂ) (f g : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : matFirst w (f + g) = matFirst w f + matFirst w g := by
  funext m; simp only [matFirst, Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma matFirst_sub (w : Fin 2 → Fin 2 → Space3 → ℂ) (f g : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : matFirst w (f - g) = matFirst w f - matFirst w g := by
  funext m; simp only [matFirst, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

lemma matSecond_add (w : Fin 2 → Fin 2 → Space3 → ℂ) (f g : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : matSecond w (f + g) = matSecond w f + matSecond w g := by
  funext m; simp only [matSecond, Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma matSecond_sub (w : Fin 2 → Fin 2 → Space3 → ℂ) (f g : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : matSecond w (f - g) = matSecond w f - matSecond w g := by
  funext m; simp only [matSecond, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

/-- The mean values of a symmetric map `Q`, for a sum and a difference with `Q f`. -/
lemma mean_values {ι : Type*} [Fintype ι] {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] {Q : (ι → P) → ι → P} (ha : ∀ f g, Q (f + g) = Q f + Q g) (hs : ∀ f g, Q (f - g) = Q f - Q g)
    (sym : ∀ f g, ∑ m, ⟪Q f m, g m⟫_ℂ = ∑ m, ⟪f m, Q g m⟫_ℂ) (f : ι → P) :
    (∑ m, ⟪(f + Q f) m, Q (f + Q f) m⟫_ℂ).re - (∑ m, ⟪(f - Q f) m, Q (f - Q f) m⟫_ℂ).re = 4 * ∑ m, ‖Q f m‖ ^ 2 := by
  have e : ∑ m, ⟪f m, Q (Q f) m⟫_ℂ = ((∑ m, ‖Q f m‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sym]; push_cast
    exact Finset.sum_congr rfl fun m _ => inner_self_eq_norm_sq_to_K _
  have e' : ∑ m, ⟪Q f m, Q f m⟫_ℂ = ((∑ m, ‖Q f m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun m _ => inner_self_eq_norm_sq_to_K _
  simp only [ha, hs, Pi.add_apply, Pi.sub_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib, e, e', Complex.add_re, Complex.sub_re,
    Complex.ofReal_re]
  ring

/-! ## B. The limit -/

section Limit

variable {A₁ A₂ : FlyingAtom}

/-- The four counts of the model as mean values, and their sum. -/
lemma sum_model_size (φ₁ φ₂ : ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : ∑ i, ∑ j, ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ = sizeOf₂ f ^ 2 := by
  have k := sum_modelCount (A₁ := A₁) (A₂ := A₂) φ₁ φ₂ univ f
  simp only [Measure.restrict_univ] at k
  have s : ∀ m, ‖f m‖ ^ 2 = ∫ κ, ‖f m κ‖ ^ 2 := fun m => norm_sq_packet _
  rw [sizeOf₂_sq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, s]
  have i := fun m => integrable_norm_sq_packet (f m)
  have e : ∫ κ, ((‖f (0, 0) κ‖ ^ 2 + ‖f (1, 1) κ‖ ^ 2) + (‖f (0, 1) κ‖ ^ 2 + ‖f (1, 0) κ‖ ^ 2)) = ((∫ κ, ‖f (0, 0) κ‖ ^ 2) + ∫ κ, ‖f (1, 1) κ‖ ^ 2) + ((∫ κ, ‖f (0, 1) κ‖ ^ 2) + ∫ κ, ‖f (1, 0) κ‖ ^ 2) :=
    (integral_add ((i _).add (i _)) ((i _).add (i _))).trans (congrArg₂ (· + ·) (integral_add (i _) (i _)) (integral_add (i _) (i _)))
  rw [← add_assoc, k, e]
  ring

/-- The pulses are over in time, and the beams have at most the strength `B`. -/
structure InTime (A₁ A₂ : FlyingAtom) (B σ ρ₀ ρ₁ : ℝ) : Prop where
  ne₁ : A₁.p ≠ A₁.p'
  ne₂ : A₂.p ≠ A₂.p'
  beam : ∀ κ, A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B
  mirror₁ : A₁.mirror.duration ≤ σ
  mirror₂ : A₂.mirror.duration ≤ σ
  before₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay
  before₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay
  after₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ₁
  after₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ₁

/-- The pair that starts as `f`, in the frame that turns with the lasers, after the free flight of the time `t`. -/
noncomputable def freeStart (A₁ A₂ : FlyingAtom) (t : ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : Fin 2 × Fin 2 → Packet (Both Space3 Space3) :=
  fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)

lemma freeStart_add (t : ℝ) (f g : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : freeStart A₁ A₂ t (f + g) = freeStart A₁ A₂ t f + freeStart A₁ A₂ t g := by
  funext i; simp only [freeStart, Pi.add_apply, map_add]

lemma freeStart_sub (t : ℝ) (f g : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : freeStart A₁ A₂ t (f - g) = freeStart A₁ A₂ t f - freeStart A₁ A₂ t g := by
  funext i; simp only [freeStart, Pi.sub_apply, map_sub]

lemma PairFlight.pulses {t σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} {a b : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b) :
    PairPulses A₁.mirrorLaser (A₁.splitLaser φ₁) A₂.mirrorLaser (A₂.splitLaser φ₂) t (2 * t) σ ρ₀ ρ₁ a b := ⟨h.mirror, h.split, h.flight⟩

lemma PairPulses.flight₂ {t σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} {a b : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : PairPulses A₁.mirrorLaser (A₁.splitLaser φ₁) A₂.mirrorLaser (A₂.splitLaser φ₂) t (2 * t) σ ρ₀ ρ₁ a b) : PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b := ⟨h.mirror, h.split, h.flight⟩

variable {B σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} (I : InTime A₁ A₂ B σ ρ₀ ρ₁) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
include I ht

lemma tendsto_all_counts {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {a b : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)) (start : Tendsto (fun n => ‖a n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) (i j : Fin 2) :
    Tendsto (fun n => ‖b n ρ₁ (i, j)‖ ^ 2) atTop (𝓝 (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ)) := by
  have k := tendsto_pair_counts I.ne₁ I.ne₂ I.beam I.mirror₁ I.mirror₂ I.before₁ I.before₂ I.after₁ I.after₂ f ht h start MeasurableSet.univ i j 0
  simp only [countIn, Measure.restrict_univ] at k
  refine k.congr fun n => ?_
  rw [norm_sq_packet]

/-- **No pairs leave the selected momenta.** -/
lemma tendsto_outside {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0)
    {a b : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n))
    (start : Tendsto (fun n => ‖a n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) (i j : Fin 2) : Tendsto (fun n => countIn Dᶜ (b n ρ₁ (i, j))) atTop (𝓝 0) := by
  have k := tendsto_pair_counts I.ne₁ I.ne₂ I.beam I.mirror₁ I.mirror₂ I.before₁ I.before₂ I.after₁ I.after₂ f ht h start mD.compl i j 0
  have z : ∫ κ in Dᶜ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ = 0 := by
    refine integral_eq_zero_of_ae ?_
    refine (ae_restrict_iff' mD.compl).2 ?_
    filter_upwards [ae_all_iff.2 hf] with κ hκ h
    have e : pairAt A₁ A₂ (fun n => f n) 0 κ = 0 := by funext n; simp only [pairAt, hκ n h, mul_zero, Pi.zero_apply]
    rw [modelCount, e]
    simp [branchProb, outProb]
  rwa [z] at k

omit I ht in
/-- The size of a difference from the sizes of sums and differences. -/
lemma size_outcome (x y : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) {s : Fin 2 × Fin 2 → ℝ} (hs : ∀ i, s i * s i = 1) :
    ∑ i, ∑ j, ((‖x (i, j)‖ ^ 2 + ‖y (i, j)‖ ^ 2) - s (i, j) / 2 * (‖x (i, j) + y (i, j)‖ ^ 2 - ‖x (i, j) - y (i, j)‖ ^ 2)) = sizeOf₂ ((fun i => (s i : ℂ) • x i) - y) ^ 2 := by
  rw [sizeOf₂_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 := norm_add_sq (𝕜 := ℂ) (x (i, j)) (y (i, j))
  have h2 := norm_sub_sq (𝕜 := ℂ) (x (i, j)) (y (i, j))
  have h3 := norm_sub_sq (𝕜 := ℂ) ((s (i, j) : ℂ) • x (i, j)) (y (i, j))
  rw [inner_smul_left, Complex.conj_ofReal, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq (s (i, j)), hs, one_mul] at h3
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h1 h2 h3
  rw [Pi.sub_apply, h1, h2, h3]; ring

omit I ht in
lemma outcome_limit (φ₁ φ₂ : ℝ) (f q : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (s : Fin 2 × Fin 2 → ℝ)
    (mean : (∑ i, ∑ j, s (i, j) * ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => (f + q) n) 0 i j κ) - ∑ i, ∑ j, s (i, j) * ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => (f - q) n) 0 i j κ = 4 * sizeOf₂ q ^ 2) :
    ∑ i, ∑ j, ((∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) + (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => q n) 0 i j κ) -
      s (i, j) / 2 * ((∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => (f + q) n) 0 i j κ) - ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => (f - q) n) 0 i j κ)) = sizeOf₂ f ^ 2 - sizeOf₂ q ^ 2 := by
  have e1 := sum_model_size (A₁ := A₁) (A₂ := A₂) φ₁ φ₂ f
  have e2 := sum_model_size (A₁ := A₁) (A₂ := A₂) φ₁ φ₂ q
  simp only [Fin.sum_univ_two] at e1 e2 mean ⊢
  linarith

/-- What two flights with the starts `f` and `Q f` have to do with each other, for mean values given by `Q`. -/
lemma tendsto_outcome {f q : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {a b a' b' : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)) (start : Tendsto (fun n => ‖a n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0))
    (h' : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a' n) (b' n)) (start' : Tendsto (fun n => ‖a' n 0 - freeStart A₁ A₂ (t n) q‖) atTop (𝓝 0)) (s : Fin 2 × Fin 2 → ℝ) (hs : ∀ i, s i * s i = 1)
    (mean : (∑ i, ∑ j, s (i, j) * ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => (f + q) n) 0 i j κ) - ∑ i, ∑ j, s (i, j) * ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => (f - q) n) 0 i j κ = 4 * sizeOf₂ q ^ 2) :
    Tendsto (fun n => sizeOf₂ ((fun i => (s i : ℂ) • b n ρ₁ i) - b' n ρ₁) ^ 2) atTop (𝓝 (sizeOf₂ f ^ 2 - sizeOf₂ q ^ 2)) := by
  have hp := fun n => ((h n).pulses.add (h' n).pulses).flight₂
  have hm := fun n => ((h n).pulses.sub (h' n).pulses).flight₂
  have sp : Tendsto (fun n => ‖(a n + a' n) 0 - freeStart A₁ A₂ (t n) (f + q)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using start.add start')
    rw [freeStart_add, Pi.add_apply, add_sub_add_comm]; exact norm_add_le _ _
  have sm : Tendsto (fun n => ‖(a n - a' n) 0 - freeStart A₁ A₂ (t n) (f - q)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using start.add start')
    rw [freeStart_sub, Pi.sub_apply, sub_sub_sub_comm]; exact norm_sub_le _ _
  have k1 := fun i j => tendsto_all_counts I ht h start i j
  have k2 := fun i j => tendsto_all_counts I ht h' start' i j
  have k3 := fun i j => tendsto_all_counts I ht hp sp i j
  have k4 := fun i j => tendsto_all_counts I ht hm sm i j
  have k : ∀ i j, Tendsto (fun n => (‖b n ρ₁ (i, j)‖ ^ 2 + ‖b' n ρ₁ (i, j)‖ ^ 2) - s (i, j) / 2 * (‖b n ρ₁ (i, j) + b' n ρ₁ (i, j)‖ ^ 2 - ‖b n ρ₁ (i, j) - b' n ρ₁ (i, j)‖ ^ 2)) atTop _ := fun i j =>
    ((k1 i j).add (k2 i j)).sub (((k3 i j).sub (k4 i j)).const_mul (s (i, j) / 2))
  have k' := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ => tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun j _ => k i j
  rw [outcome_limit φ₁ φ₂ f q s mean] at k'
  exact k'.congr fun n => size_outcome _ _ hs

omit I ht in
lemma readout_symm (A : FlyingAtom) (φ : ℝ) (s : Fin 2 → ℝ) (m n : Fin 2) (κ : Space3) : conj (A.readout φ s m n κ) = A.readout φ s n m κ := conj_readout _ _ _ _

/-- **The outcome of the first atom comes from a start that depends on its own laser phase only.** -/
theorem tendsto_outcome_first {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {a b a' b' : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)) (start : Tendsto (fun n => ‖a n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0))
    (h' : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a' n) (b' n)) (start' : Tendsto (fun n => ‖a' n 0 - freeStart A₁ A₂ (t n) (matFirst (A₁.readout φ₁ sign) f)‖) atTop (𝓝 0)) :
    Tendsto (fun n => sizeOf₂ ((fun i => (sign i.1 : ℂ) • b n ρ₁ i) - b' n ρ₁) ^ 2) atTop (𝓝 (sizeOf₂ f ^ 2 - sizeOf₂ (matFirst (A₁.readout φ₁ sign) f) ^ 2)) := by
  refine tendsto_outcome I ht h start h' start' (fun i => sign i.1) (fun i => sign_mul_self _) ?_
  have k := mean_values (Q := matFirst (A₁.readout φ₁ sign)) (matFirst_add _) (matFirst_sub _) (inner_matFirst (A₁.tame_readout φ₁ sign) (readout_symm A₁ φ₁ sign)) f
  rw [← sum_modelCount_first A₁ A₂ φ₁ φ₂, ← sum_modelCount_first A₁ A₂ φ₁ φ₂, Complex.ofReal_re, Complex.ofReal_re, ← sizeOf₂_sq] at k
  exact k

/-- **The same for the second atom.** -/
theorem tendsto_outcome_second {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {a b a' b' : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)) (start : Tendsto (fun n => ‖a n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0))
    (h' : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a' n) (b' n)) (start' : Tendsto (fun n => ‖a' n 0 - freeStart A₁ A₂ (t n) (matSecond (A₂.readout φ₂ sign) f)‖) atTop (𝓝 0)) :
    Tendsto (fun n => sizeOf₂ ((fun i => (sign i.2 : ℂ) • b n ρ₁ i) - b' n ρ₁) ^ 2) atTop (𝓝 (sizeOf₂ f ^ 2 - sizeOf₂ (matSecond (A₂.readout φ₂ sign) f) ^ 2)) := by
  refine tendsto_outcome I ht h start h' start' (fun i => sign i.2) (fun i => sign_mul_self _) ?_
  have k := mean_values (Q := matSecond (A₂.readout φ₂ sign)) (matSecond_add _) (matSecond_sub _) (inner_matSecond (A₂.tame_readout φ₂ sign) (readout_symm A₂ φ₂ sign)) f
  rw [← sum_modelCount_second A₁ A₂ φ₁ φ₂, ← sum_modelCount_second A₁ A₂ φ₁ φ₂, Complex.ofReal_re, Complex.ofReal_re, ← sizeOf₂_sq] at k
  exact k

omit I ht in
/-- The correlation of the model as a scalar product of two vectors, one for each atom. -/
lemma model_corr_eq (φ₁ φ₂ : ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    corr (fun i j => ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) = ⟪asVector (matFirst (A₁.readout φ₁ sign) f), asVector (matSecond (A₂.readout φ₂ sign) f)⟫_ℝ := by
  rw [inner_asVector_eq, ← sum_modelCount_both, Complex.ofReal_re]
  simp only [corr, Fin.sum_univ_two, sign]
  simp only [ite_true, Fin.isValue, one_ne_zero, ite_false]
  ring

omit I ht in
/-- **`S` of the model is that of four vectors**, two for each atom. -/
theorem model_chsh_eq (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (a₀ a₁ b₀ b₁ : ℝ) :
    countCHSH (fun φ₁ φ₂ i j => ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁ = vectorCHSH (asVector (matFirst (A₁.readout a₀ sign) f)) (asVector (matFirst (A₁.readout a₁ sign) f))
      (asVector (matSecond (A₂.readout b₀ sign) f)) (asVector (matSecond (A₂.readout b₁ sign) f)) / sizeOf₂ f ^ 2 := by
  have e : ∀ φ₁ φ₂, (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 0 0 κ) + (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 0 1 κ) + (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 1 0 κ) +
      (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 1 1 κ) = sizeOf₂ f ^ 2 := fun φ₁ φ₂ => by
    rw [← sum_model_size (A₁ := A₁) (A₂ := A₂) φ₁ φ₂ f]; simp only [Fin.sum_univ_two]; ring
  simp only [countCHSH, bellS, e, model_corr_eq, vectorCHSH]
  ring

end Limit

end PhyslibColdAtoms.Scattering
