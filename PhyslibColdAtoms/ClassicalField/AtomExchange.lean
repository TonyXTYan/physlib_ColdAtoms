/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# One atom joins or leaves a mode of a classical field

## Overview

A classical field `C` describes the strongly occupied modes of a Bose gas: `‖C‖²` is its number of
atoms. Take one normalised mode `χ`, with the amplitude `c = ⟪χ, C⟫` and the content `X = |c|²`.
When an atom joins the mode from outside, or leaves it, the content jumps to `Y = X + 1` or
`Y = X - 1`. The jump fixes the size of the new amplitude but not its phase. If the phase stayed as
it is, the amplitude would on average not follow linear gain and loss, `dc/dt = (G - L)/2 · c`, so
the phase has to turn by some angle `θ`, to either side with equal chance. This file finds the
angle.

## Key results

* `norm_sq_exchange`, `norm_sq_gain`, `norm_sq_loss` : the event changes the number of atoms by
  exactly `Y - X`, so by one atom, whatever the angle.
* `exchange_reverse` : the reverse event, with the opposite turn, restores the field exactly.
* `meanChange_eq_iff` : the average amplitude changes by the fraction `(Y - X)/(X + Y)` for one
  angle in `[0, π/2]` and no other, `sin θ = |Y - X|/(X + Y)`. For one atom this is `1/(X + Y)`.
* `meanDrift_exchangeAngle`, `meanDrift_eq_iff` : with gains at the rate `G(X + 1/2)` and losses at
  `L(X - 1/2)` this angle, and only this one, gives the linear rate `(G - L)/2` at every `X > 1`,
  for all constants `G` and `L`.
* `gain_of_reversible`, `gain_of_reversible_ne` : below one atom no loss is possible, and no angle
  that is right above one atom and the same for an event and its reverse gives `(G - L)/2` there.
* `gain_sq_exchangeAngle`, `loss_sq_exchangeAngle` : the average of `c²` is still off by terms of
  order `1/X²`.

## What is assumed

That a transfer of atoms may be described by such jumps of a classical field, with these rates and
with constant `G` and `L`, is a hypothesis. The rates are the usual `G(n + 1)` and `L n` of a Bose
mode with `n = X - 1/2`, where the half atom is the one of symmetric operator ordering. "Average"
and "rate of the average" are the finite sums written in the definitions `meanChange` and
`meanDrift`: the random process itself is not constructed here.
-/

open Real

namespace PhyslibColdAtoms.AtomExchange

/-! ## The amplitude in one event -/

/-- The factor by which the amplitude is multiplied when the content of the mode goes from `X` to
`Y` and the phase turns by `θ`: size `√(Y/X)`, angle `θ`. -/
noncomputable def exchangeFactor (X Y θ : ℝ) : ℂ := (√(Y / X) : ℝ) * Complex.exp (θ * Complex.I)

theorem norm_sq_exchangeFactor {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (θ : ℝ) :
    ‖exchangeFactor X Y θ‖ ^ 2 = Y / X := by
  rw [exchangeFactor, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg hY hX.le)]

private theorem sqrt_div_mul_sqrt_div {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    √(X / Y) * √(Y / X) = 1 := by
  rw [← Real.sqrt_mul (by positivity), show X / Y * (Y / X) = 1 by field_simp, Real.sqrt_one]

/-- An event followed by its reverse, with the opposite turn, gives the old amplitude back. -/
theorem exchangeFactor_reverse {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (θ : ℝ) :
    exchangeFactor Y X (-θ) * exchangeFactor X Y θ = 1 := by
  have h : Complex.exp ((-θ : ℝ) * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  calc exchangeFactor Y X (-θ) * exchangeFactor X Y θ
      = ((√(X / Y) * √(Y / X) : ℝ) : ℂ) *
          (Complex.exp ((-θ : ℝ) * Complex.I) * Complex.exp (θ * Complex.I)) := by
        simp only [exchangeFactor]; push_cast; ring
    _ = 1 := by rw [sqrt_div_mul_sqrt_div hX hY, h]; simp

/-- Relative change of the amplitude in one event, averaged over the turns `θ` and `-θ`. -/
noncomputable def meanChange (X Y θ : ℝ) : ℝ := √(Y / X) * cos θ - 1

/-- `meanChange` is the average over the two turns. -/
theorem average_exchangeFactor (X Y θ : ℝ) :
    (exchangeFactor X Y θ + exchangeFactor X Y (-θ)) / 2 - 1 = (meanChange X Y θ : ℂ) := by
  simp only [exchangeFactor, meanChange, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]; ring

/-- An event that empties the mode takes the whole amplitude away, whatever the angle. -/
theorem meanChange_zero (X θ : ℝ) : meanChange X 0 θ = -1 := by simp [meanChange]

theorem meanChange_eq_meanChange_iff {X Y θ θ' : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    meanChange X Y θ = meanChange X Y θ' ↔ cos θ = cos θ' := by
  have h : √(Y / X) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp [meanChange, h]

/-- The larger the turn, the smaller the average amplitude. -/
theorem meanChange_strictAntiOn {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    StrictAntiOn (meanChange X Y) (Set.Icc 0 π) := by
  intro a ha b hb hab
  have h : 0 < √(Y / X) := Real.sqrt_pos.2 (by positivity)
  have := mul_lt_mul_of_pos_left (strictAntiOn_cos ha hb hab) h
  unfold meanChange; linarith

/-! ## The angle -/

/-- The angle by which the phase turns: `sin θ = |Y - X|/(X + Y)`, which is `1/(X + Y)` for one
atom. -/
noncomputable def exchangeAngle (X Y : ℝ) : ℝ := arcsin (|Y - X| / (X + Y))

/-- An event and its reverse have the same angle. -/
theorem exchangeAngle_comm (X Y : ℝ) : exchangeAngle X Y = exchangeAngle Y X := by
  rw [exchangeAngle, exchangeAngle, abs_sub_comm, add_comm]

private theorem sine_mem {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) :
    0 ≤ |Y - X| / (X + Y) ∧ |Y - X| / (X + Y) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith), abs_le]; constructor <;> linarith

theorem sin_exchangeAngle {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) :
    sin (exchangeAngle X Y) = |Y - X| / (X + Y) :=
  Real.sin_arcsin (by linarith [(sine_mem hX hY).1]) (sine_mem hX hY).2

/-- **One atom more: `sin θ = 1/(X + Y)`.** -/
theorem sin_exchangeAngle_gain {X : ℝ} (hX : 0 < X) :
    sin (exchangeAngle X (X + 1)) = 1 / (X + (X + 1)) := by
  rw [sin_exchangeAngle hX (by linarith)]; simp

/-- **One atom less: `sin θ = 1/(X + Y)`.** -/
theorem sin_exchangeAngle_loss {X : ℝ} (hX : 1 ≤ X) :
    sin (exchangeAngle X (X - 1)) = 1 / (X + (X - 1)) := by
  rw [sin_exchangeAngle (by linarith) (by linarith)]; simp

theorem exchangeAngle_mem {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) :
    exchangeAngle X Y ∈ Set.Icc 0 (π / 2) :=
  ⟨Real.arcsin_nonneg.2 (sine_mem hX hY).1, Real.arcsin_le_pi_div_two _⟩

/-- With this angle the average amplitude changes by exactly the fraction `(Y - X)/(X + Y)`. -/
theorem meanChange_exchangeAngle {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) :
    meanChange X Y (exchangeAngle X Y) = (Y - X) / (X + Y) := by
  have hS : 0 < X + Y := by linarith
  have h1 : 1 - (|Y - X| / (X + Y)) ^ 2 = 4 * X * Y / (X + Y) ^ 2 := by
    rw [div_pow, sq_abs]; field_simp; ring
  have h2 : √(Y / X) * cos (exchangeAngle X Y) = 2 * Y / (X + Y) := by
    rw [exchangeAngle, Real.cos_arcsin, h1, ← Real.sqrt_mul (by positivity),
      show Y / X * (4 * X * Y / (X + Y) ^ 2) = (2 * Y / (X + Y)) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [meanChange, h2]; field_simp; ring

/-- **The angle is forced.** Of all turns in `[0, π/2]` only `exchangeAngle` changes the average
amplitude by the fraction `(Y - X)/(X + Y)`. This needs `Y > 0`: if the event empties the mode, the
angle has no effect (`meanChange_zero`). -/
theorem meanChange_eq_iff {X Y θ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hθ : θ ∈ Set.Icc 0 (π / 2)) :
    meanChange X Y θ = (Y - X) / (X + Y) ↔ θ = exchangeAngle X Y := by
  have hsub : Set.Icc 0 (π / 2) ⊆ Set.Icc 0 π := Set.Icc_subset_Icc_right (by linarith [pi_pos])
  rw [← meanChange_exchangeAngle hX hY.le]
  exact (meanChange_strictAntiOn hX hY).injOn.eq_iff (hsub hθ) (hsub (exchangeAngle_mem hX hY.le))

/-! ## The damping it gives -/

/-- Rate of change of the average amplitude, divided by the amplitude, for a mode with the content
`X ≥ 1`: gains of one atom at the rate `G(X + 1/2)`, losses of one atom at the rate `L(X - 1/2)`,
each with the turn `angle X Y`. -/
noncomputable def meanDrift (angle : ℝ → ℝ → ℝ) (G L X : ℝ) : ℝ :=
  G * (X + 1 / 2) * meanChange X (X + 1) (angle X (X + 1))
    + L * (X - 1 / 2) * meanChange X (X - 1) (angle X (X - 1))

private theorem gain_iff {X m : ℝ} (hX : 0 < X) :
    (X + 1 / 2) * m = 1 / 2 ↔ m = (X + 1 - X) / (X + (X + 1)) := by
  rw [eq_div_iff (show X + (X + 1) ≠ 0 by linarith)]; constructor <;> intro h <;> linarith

private theorem loss_iff {X m : ℝ} (hX : 1 ≤ X) :
    (X - 1 / 2) * m = -(1 / 2) ↔ m = (X - 1 - X) / (X + (X - 1)) := by
  rw [eq_div_iff (by linarith)]; constructor <;> intro h <;> linarith

theorem gain_exchangeAngle {X : ℝ} (hX : 0 < X) :
    (X + 1 / 2) * meanChange X (X + 1) (exchangeAngle X (X + 1)) = 1 / 2 :=
  (gain_iff hX).2 (meanChange_exchangeAngle hX (by linarith))

theorem loss_exchangeAngle {X : ℝ} (hX : 1 ≤ X) :
    (X - 1 / 2) * meanChange X (X - 1) (exchangeAngle X (X - 1)) = -(1 / 2) :=
  (loss_iff hX).2 (meanChange_exchangeAngle (by linarith) (by linarith))

/-- **Linear gain and loss, exactly:** with `sin θ = 1/(X + Y)` the average amplitude changes at the
rate `(G - L)/2` at every content `X ≥ 1`, not only for a strongly filled mode. -/
theorem meanDrift_exchangeAngle (G L : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    meanDrift exchangeAngle G L X = (G - L) / 2 := by
  rw [meanDrift, mul_assoc, mul_assoc, gain_exchangeAngle (by linarith), loss_exchangeAngle hX]
  ring

/-- **No other angle does this.** If the turns lie in `[0, π/2]` and the rate is `(G - L)/2` for
all `G, L ≥ 0`, both turns are those of `exchangeAngle`. At `X = 1` the loss empties the mode and
its angle is free, so `X > 1` here. -/
theorem meanDrift_eq_iff {angle : ℝ → ℝ → ℝ} {X : ℝ} (hX : 1 < X)
    (hg : angle X (X + 1) ∈ Set.Icc 0 (π / 2)) (hl : angle X (X - 1) ∈ Set.Icc 0 (π / 2)) :
    (∀ G L : ℝ, 0 ≤ G → 0 ≤ L → meanDrift angle G L X = (G - L) / 2) ↔
      angle X (X + 1) = exchangeAngle X (X + 1) ∧ angle X (X - 1) = exchangeAngle X (X - 1) := by
  constructor
  · intro h
    have h1 := h 1 0 zero_le_one le_rfl
    have h2 := h 0 1 le_rfl zero_le_one
    simp only [meanDrift, one_mul, zero_mul, add_zero, zero_add] at h1 h2
    exact ⟨(meanChange_eq_iff (by linarith) (by linarith) hg).1
        ((gain_iff (by linarith)).1 (by linarith)),
      (meanChange_eq_iff (by linarith) (by linarith) hl).1 ((loss_iff hX.le).1 (by linarith))⟩
  · rintro ⟨h1, h2⟩ G L - -
    rw [← meanDrift_exchangeAngle G L hX.le, meanDrift, meanDrift, h1, h2]

/-! ## Below one atom

For `X < 1` no whole atom can leave the mode, so only the gain is left. -/

/-- Below one atom the gain alone acts, and with `exchangeAngle` the average amplitude grows at the
rate `G/2`, where linear gain and loss would want `(G - L)/2`. -/
theorem gain_only_exchangeAngle (G : ℝ) {X : ℝ} (hX : 0 < X) :
    G * (X + 1 / 2) * meanChange X (X + 1) (exchangeAngle X (X + 1)) = G / 2 := by
  rw [mul_assoc, gain_exchangeAngle hX]; ring

/-- **Reversibility fixes the gain below one atom.** Suppose a gain and its reverse have the same
angle, of any size, and the loss from `X + 1` to `X` changes the average amplitude as linear loss
does. Then the gain at `X` acts at the rate `G/2`. -/
theorem gain_of_reversible {angle : ℝ → ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hsymm : angle X (X + 1) = angle (X + 1) X)
    (hloss : meanChange (X + 1) X (angle (X + 1) X) = (X - (X + 1)) / (X + 1 + X)) (G : ℝ) :
    G * (X + 1 / 2) * meanChange X (X + 1) (angle X (X + 1)) = G / 2 := by
  have h1 : 0 < X + 1 := by linarith
  rw [← meanChange_exchangeAngle h1 hX.le, meanChange_eq_meanChange_iff h1 hX, ← hsymm,
    exchangeAngle_comm, ← meanChange_eq_meanChange_iff hX h1] at hloss
  rw [hloss, gain_only_exchangeAngle G hX]

/-- **So no such angle gives linear gain and loss below one atom:** with `L ≠ 0` the rate `G/2` of
the gain, the only event there, is not `(G - L)/2`. -/
theorem gain_of_reversible_ne {angle : ℝ → ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hsymm : angle X (X + 1) = angle (X + 1) X)
    (hloss : meanChange (X + 1) X (angle (X + 1) X) = (X - (X + 1)) / (X + 1 + X)) (G : ℝ) {L : ℝ}
    (hL : L ≠ 0) :
    G * (X + 1 / 2) * meanChange X (X + 1) (angle X (X + 1)) ≠ (G - L) / 2 := by
  rw [gain_of_reversible hX hsymm hloss]
  intro h; exact hL (by linarith)

/-- If reversibility is given up, another angle for the gain alone does give `(G - L)/2`, as long as
`L ≤ 2G(X + 1)`. It depends on `L/G`, not only on the contents `X` and `Y`. -/
theorem exists_gain_angle {G L X : ℝ} (hG : 0 < G) (hL : 0 ≤ L) (hX : 0 < X)
    (hLG : L ≤ 2 * G * (X + 1)) :
    ∃ θ ∈ Set.Icc 0 (π / 2), G * (X + 1 / 2) * meanChange X (X + 1) θ = (G - L) / 2 := by
  -- `a` is the wanted factor of the average amplitude, `κ` the cosine of the angle
  set a := (2 * G * (X + 1) - L) / (G * (2 * X + 1)) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  set κ := √(X / (X + 1)) * a with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by
    have h1 : a ≤ 2 * (X + 1) / (2 * X + 1) := by
      rw [ha, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hL (by linarith : 0 ≤ 2 * X + 1)]
    have h2 : a ^ 2 ≤ (2 * (X + 1) / (2 * X + 1)) ^ 2 := pow_le_pow_left₀ ha0 h1 2
    have h3 : κ ^ 2 ≤ 1 := by
      rw [hκ, mul_pow, Real.sq_sqrt (by positivity)]
      calc X / (X + 1) * a ^ 2 ≤ X / (X + 1) * (2 * (X + 1) / (2 * X + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * X * (X + 1) / (2 * X + 1) ^ 2 := by field_simp; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  refine ⟨arccos κ, ⟨arccos_nonneg _, arccos_le_pi_div_two.2 hκ0⟩, ?_⟩
  have h4 : √((X + 1) / X) * κ = a := by
    rw [hκ, ← mul_assoc, sqrt_div_mul_sqrt_div (by linarith) hX, one_mul]
  rw [meanChange, Real.cos_arccos (by linarith) hκ1, h4, ha]
  field_simp; ring

/-! ## What the angle does not touch: detailed balance -/

/-- For one mode with constant `G` and `L` the weight `(G/L)^X` makes each gain as frequent as the
loss that undoes it. No angle enters. That this weight is the only stationary one, or that it is
reached, is not claimed. -/
theorem exchange_balance {G L : ℝ} (hG : 0 < G) (hL : 0 < L) (X : ℝ) :
    (G / L) ^ X * (G * (X + 1 / 2)) = (G / L) ^ (X + 1) * (L * ((X + 1) - 1 / 2)) := by
  rw [Real.rpow_add (by positivity), Real.rpow_one]; field_simp; ring

/-! ## What one angle cannot do: the square of the amplitude

Under linear gain and loss without noise in the phase the average of `c²` changes at the rate `G -
L`. The angle that is right for `c` misses this by terms of order `1/X²`. -/

/-- Relative change of the squared amplitude in one event, averaged over the turns `θ` and `-θ`. -/
noncomputable def meanChangeSq (X Y θ : ℝ) : ℝ := Y / X * cos (2 * θ) - 1

theorem average_exchangeFactor_sq {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (θ : ℝ) :
    (exchangeFactor X Y θ ^ 2 + exchangeFactor X Y (-θ) ^ 2) / 2 - 1
      = (meanChangeSq X Y θ : ℂ) := by
  have e (t : ℝ) : exchangeFactor X Y t ^ 2
      = ((Y / X : ℝ) : ℂ) * Complex.exp ((2 * t : ℝ) * Complex.I) := by
    rw [exchangeFactor, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg hY hX.le),
      ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  rw [e, e, meanChangeSq, mul_neg, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]; ring

private theorem cos_two_mul_exchangeAngle {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) :
    cos (2 * exchangeAngle X Y) = 1 - 2 * ((Y - X) / (X + Y)) ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq', sin_exchangeAngle hX hY, div_pow, sq_abs, div_pow]; ring

theorem gain_sq_exchangeAngle {X : ℝ} (hX : 0 < X) :
    (X + 1 / 2) * meanChangeSq X (X + 1) (exchangeAngle X (X + 1))
      = 1 - 1 / (2 * X * (2 * X + 1)) := by
  have h : 2 * X + 1 ≠ 0 := by linarith
  rw [meanChangeSq, cos_two_mul_exchangeAngle hX (by linarith),
    show X + (X + 1) = 2 * X + 1 by ring]
  field_simp; ring

theorem loss_sq_exchangeAngle {X : ℝ} (hX : 1 ≤ X) :
    (X - 1 / 2) * meanChangeSq X (X - 1) (exchangeAngle X (X - 1))
      = -1 + 1 / (2 * X * (2 * X - 1)) := by
  rw [meanChangeSq, cos_two_mul_exchangeAngle (by linarith) (by linarith)]
  obtain ⟨u, rfl⟩ : ∃ u, X = (u + 1) / 2 := ⟨2 * X - 1, by ring⟩
  have h0 : u ≠ 0 := by linarith
  have h1 : u + 1 ≠ 0 := by linarith
  rw [show (u + 1) / 2 + ((u + 1) / 2 - 1) = u by ring, show 2 * ((u + 1) / 2) - 1 = u by ring]
  field_simp; ring

/-! ## The whole field

`E` is the space of the field, with any number of modes, and `χ` is a normalised mode. -/

section Field

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The field `C` after its part along the mode `χ` is multiplied by `z`. The rest stays. -/
noncomputable def exchange (χ : E) (z : ℂ) (C : E) : E := C + ((z - 1) * ⟪χ, C⟫_ℂ) • χ

theorem inner_exchange {χ : E} (hχ : ‖χ‖ = 1) (z : ℂ) (C : E) :
    ⟪χ, exchange χ z C⟫_ℂ = z * ⟪χ, C⟫_ℂ := by
  have h : ⟪χ, χ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hχ]; simp
  rw [exchange, inner_add_right, inner_smul_right, h]; ring

/-- Everything orthogonal to the mode is left alone. -/
theorem exchange_sub_inner_smul {χ : E} (hχ : ‖χ‖ = 1) (z : ℂ) (C : E) :
    exchange χ z C - ⟪χ, exchange χ z C⟫_ℂ • χ = C - ⟪χ, C⟫_ℂ • χ := by
  rw [inner_exchange hχ, exchange, sub_mul, one_mul, sub_smul]; abel

theorem exchange_exchange {χ : E} (hχ : ‖χ‖ = 1) (w z : ℂ) (C : E) :
    exchange χ w (exchange χ z C) = exchange χ (w * z) C := by
  rw [exchange, inner_exchange hχ, exchange, exchange, add_assoc, ← add_smul]; congr 2; ring

private theorem norm_sq_split {χ : E} (hχ : ‖χ‖ = 1) (C : E) :
    ‖C‖ ^ 2 = ‖C - ⟪χ, C⟫_ℂ • χ‖ ^ 2 + ‖⟪χ, C⟫_ℂ‖ ^ 2 := by
  have h : ⟪χ, χ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hχ]; simp
  have ho : ⟪C - ⟪χ, C⟫_ℂ • χ, ⟪χ, C⟫_ℂ • χ⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, h, mul_one, inner_conj_symm, sub_self,
      mul_zero]
  have := norm_add_sq (𝕜 := ℂ) (C - ⟪χ, C⟫_ℂ • χ) (⟪χ, C⟫_ℂ • χ)
  rw [sub_add_cancel, ho] at this
  simpa [norm_smul, hχ] using this

/-- **The number of atoms in the field changes by exactly `Y - X`,** whatever the angle. -/
theorem norm_sq_exchange {χ : E} (hχ : ‖χ‖ = 1) {C : E} {X Y : ℝ} (hC : ‖⟪χ, C⟫_ℂ‖ ^ 2 = X)
    (hX : 0 < X) (hY : 0 ≤ Y) (θ : ℝ) :
    ‖exchange χ (exchangeFactor X Y θ) C‖ ^ 2 = ‖C‖ ^ 2 + (Y - X) := by
  rw [norm_sq_split hχ (exchange χ _ C), exchange_sub_inner_smul hχ, inner_exchange hχ, norm_mul,
    mul_pow, norm_sq_exchangeFactor hX hY, hC, div_mul_cancel₀ _ hX.ne', norm_sq_split hχ C, hC]
  ring

/-- An atom that joins the mode adds exactly one to the number of atoms. -/
theorem norm_sq_gain {χ : E} (hχ : ‖χ‖ = 1) {C : E} {X : ℝ} (hC : ‖⟪χ, C⟫_ℂ‖ ^ 2 = X) (hX : 0 < X)
    (θ : ℝ) : ‖exchange χ (exchangeFactor X (X + 1) θ) C‖ ^ 2 = ‖C‖ ^ 2 + 1 := by
  rw [norm_sq_exchange hχ hC hX (by linarith)]; ring

/-- An atom that leaves the mode takes exactly one from the number of atoms. The mode must hold at
least one. -/
theorem norm_sq_loss {χ : E} (hχ : ‖χ‖ = 1) {C : E} {X : ℝ} (hC : ‖⟪χ, C⟫_ℂ‖ ^ 2 = X) (hX : 1 ≤ X)
    (θ : ℝ) : ‖exchange χ (exchangeFactor X (X - 1) θ) C‖ ^ 2 = ‖C‖ ^ 2 - 1 := by
  rw [norm_sq_exchange hχ hC (by linarith) (by linarith)]; ring

/-- **Run backwards, the event is undone exactly:** the reverse event with the opposite turn
restores the whole field. `exchangeAngle_comm` says that both directions have the same angle. -/
theorem exchange_reverse {χ : E} (hχ : ‖χ‖ = 1) (C : E) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (θ : ℝ) :
    exchange χ (exchangeFactor Y X (-θ)) (exchange χ (exchangeFactor X Y θ) C) = C := by
  rw [exchange_exchange hχ, exchangeFactor_reverse hX hY]; simp [exchange]

/-- Averaged over the two turns, the field changes along the mode only. -/
theorem average_exchange (χ C : E) (X Y θ : ℝ) :
    (1 / 2 : ℂ) • (exchange χ (exchangeFactor X Y θ) C + exchange χ (exchangeFactor X Y (-θ)) C) - C
      = ((meanChange X Y θ : ℂ) * ⟪χ, C⟫_ℂ) • χ := by
  rw [← average_exchangeFactor]
  simp only [exchange]
  module

/-- **Linear gain and loss of the whole field.** The changes of the field in a gain and in a loss,
averaged over the two turns and weighted with their rates, add up to `(G - L)/2` times the part of
the field along the mode. -/
theorem average_exchange_drift (χ C : E) (G L : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ((G * (X + 1 / 2) : ℝ) : ℂ) • ((1 / 2 : ℂ) •
        (exchange χ (exchangeFactor X (X + 1) (exchangeAngle X (X + 1))) C
          + exchange χ (exchangeFactor X (X + 1) (-exchangeAngle X (X + 1))) C) - C)
      + ((L * (X - 1 / 2) : ℝ) : ℂ) • ((1 / 2 : ℂ) •
        (exchange χ (exchangeFactor X (X - 1) (exchangeAngle X (X - 1))) C
          + exchange χ (exchangeFactor X (X - 1) (-exchangeAngle X (X - 1))) C) - C)
      = (((G - L) / 2 : ℝ) : ℂ) • ⟪χ, C⟫_ℂ • χ := by
  rw [average_exchange, average_exchange, ← meanDrift_exchangeAngle G L hX, meanDrift]
  push_cast
  module

end Field

end PhyslibColdAtoms.AtomExchange
