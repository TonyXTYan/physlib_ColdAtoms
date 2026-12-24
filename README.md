# physlib_ColdAtoms

Lean 4 formalisations of textbook cold atom physics: levels of a harmonic trap, the ideal Bose gas
and its condensation, and the Thomas-Fermi and Bogoliubov pictures of a condensate. General quantum
mechanics lives in
[physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics), quantum optics in
[physlib_QuantumOptics](https://github.com/TonyXTYan/physlib_QuantumOptics), relativity in
[physlib_Relativity](https://github.com/TonyXTYan/physlib_Relativity).
Built on [TonyXTYan/physlib](https://github.com/TonyXTYan/physlib) (fork of
leanprover-community/physlib), pinned to commit `9e41c32` (Lean `v4.36.0`, Mathlib `v4.36.0`), and on
physlib_QuantumMechanics, pinned to `6a29ac2`.

## Contents

| Result | Lean | Status |
|---|---|---|
| Counting under a sloping plane: the number of `n ∈ ℕᵈ` with `∑ εᵢnᵢ ≤ E` is between `Eᵈ/(d! ∏ εᵢ)` and `(E + ∑ εᵢ)ᵈ/(d! ∏ εᵢ)`, for every `E ≥ 0` | `count_ge`, `count_le`, `tendsto_count` (`Trap/Counting`) | proved |
| Anisotropic harmonic trap in `d` dimensions, made of Physlib's one-dimensional oscillators: product waves solve the stationary equation with `E = ∑ (nᵢ + 1/2)ħωᵢ` | `HarmonicTrap`, `wave_tise` (`Trap/Levels`) | proved; that these are **all** the levels is not proved |
| **Number of levels below `E`**: `(E - E₀)³ ≤ 6ħ³ω₁ω₂ω₃ · N(E) ≤ (E + E₀)³` with `E₀` the lowest energy, so `N(E)/E³ → 1/(6ħ³ω₁ω₂ω₃)`; the same in any dimension | `numLevels_three_bounds`, `tendsto_numLevels_three`, `numLevels_ge`, `numLevels_le`, `tendsto_numLevels` (`Trap/Levels`) | proved |
| Round trap: `(N+1)(N+2)/2` levels with `N` quanta (from physlib_QuantumMechanics), `(N+1)(N+2)(N+3)/6` with at most `N` | `ncard_shell_three`, `six_mul_numLevels_round` (`Trap/Levels`) | proved |
| Bose occupation of one level from the weights `e^{-nx}`, `x = (E - μ)/kT`: mean `1/(eˣ - 1)`, variance `n̄(1 + n̄)`; between `e^{-x}` and `1/x`, with the limits of few and many atoms | `mean_occupation`, `variance_occupation`, `exp_neg_lt_bose`, `bose_lt_inv`, `inv_sub_half_lt_bose`, `tendsto_bose_mul_exp`, `tendsto_mul_bose` (`BoseGas/Occupation`) | proved; the grand canonical weights are the starting point |
| **Detailed balance**: with factors `1 + n` for the final levels, collisions `1 + 2 ⇄ 3 + 4` that conserve energy run equally fast both ways; **and only** the Bose occupation has this property | `detailed_balance`, `eq_bose_of_balance` (`BoseGas/Occupation`) | proved; converse for continuous `n(E) > 0` on `E ≥ 0` |
| Ideal Bose gas in a trap, `d ≥ 2`: atoms in excited levels `= ∑ₖ zᵏ(∏ᵢ 1/(1 - e^{-kħωᵢ/k_BT}) - 1)`, finite even at `z = 1` (saturation); each `N > 0` fixes one fugacity | `hasSum_excited`, `excited_le_saturated`, `existsUnique_fugacity` (`BoseGas/TrapCondensation`) | proved; no interactions |
| Saturated number: `N_ex · ∏ (ħωᵢ/k_BT) → ζ(d)` when `k_BT` is large compared with every `ħωᵢ` | `tendsto_excited`, `tendsto_saturated` (`BoseGas/TrapCondensation`, `BoseGas/CriticalTemperature`) | proved; **the sum over levels is not replaced by a density of states** |
| **Condensed fraction**: `N` atoms at `T = τT_c(N)` in a fixed trap have `N₀/N → max(0, 1 - τᵈ)` as `N → ∞`, so `1 - (T/T_c)³` in space | `tendsto_condensedFraction`, `tendsto_condensed` (same files) | proved; no interactions |
| Critical temperature `k_BT_c = ħ(N∏ωᵢ/ζ(d))^{1/d}`: factor `√6/π` in the plane, between `0.940` and `0.941` in space | `criticalTemp`, `criticalTemp_pow`, `criticalTemp_two`, `criticalTemp_three_bounds`, `zetaSum_three_bounds` (`BoseGas/CriticalTemperature`, `BoseGas/ZetaSum`) | proved |
| **Thomas-Fermi profile** `n = max(0, μ - V)/g` in an anisotropic trap: the only minimiser of `∫ (Vn + ½gn²)` at fixed `N`, and any other density costs at least `½g∫(n - n_TF)²` more | `energy_ge`, `ae_eq_of_energy_le`, `potential_add_density` (`Condensate/ThomasFermi`) | proved; hypothesis: the kinetic term of the Gross-Pitaevskii energy is dropped, with no error estimate |
| Its radii `Rᵢ = √(2μ/m)/ωᵢ`, `N = (8π/15)(μ/g)R₁R₂R₃`, `μ = (ħω̄/2)(15Na/a_ho)^{2/5}`, energy `(5/7)μN` | `integral_density`, `chemicalPotential_eq`, `chemicalPotential_pow`, `energy_density`, `energy_parts` (`Condensate/ThomasFermi`) | proved; same hypothesis, and `g = 4πħ²a/m` as the definition of the coupling |
| **Bogoliubov spectrum** `E(k) = √(ε(ε + 2gn))` of a uniform condensate, from the linearised Gross-Pitaevskii equation and from the pair Hamiltonian by `α = ua + vb†` | `linearised_iff`, `bdg_nontrivial_iff`, `diagonalise` (`Condensate/Bogoliubov`) | proved; hypotheses: the linearised equation and the quadratic Hamiltonian are the starting points |
| Its limits: `E² = (ħck)² + ε²`, `E/ħk → c = √(gn/m)`, `E - ε → gn`; Landau's critical velocity is `c`; attraction makes `0 < ħ²k² < 4m\|g\|n` unstable | `energy_eq_sound`, `tendsto_sound`, `tendsto_free`, `landau`, `unstable_iff` (`Condensate/Bogoliubov`) | proved |

No `sorry` and no added axioms: `scripts/CheckAxioms.lean` checks every declaration in the
library and fails unless it uses only `propext`, `Classical.choice` and `Quot.sound`.

## Time of flight

How a cloud expands and falls once its trap is switched off (`TimeOfFlight/`).

| Result | Lean | Status |
|---|---|---|
| **Free fall and free flight of a wave** in any dimension: `Ψ` with the spectrum `𝓕 ψ₀` solves `iħ∂ₜΨ = -(ħ²/2m)ΔΨ - m⟨g,x⟩Ψ` and starts from `ψ₀`; gravity moves the density by `½gt²` and changes nothing else; for `t > 0` it is the Fresnel integral | `wave_solves`, `wave_fourier_zero`, `norm_wave_gravity`, `wave_eq_fresnel` (`FreeWave`) | proved; no interactions; `ψ₀` and its spectrum integrable, and `\|w\|²𝓕ψ₀` too for the wave equation |
| **A long flight shows the momentum distribution**: with `L = ht/m`, `Lᵈ\|Ψ(½gt² + Lw, t)\|² = \|𝓕(e^{iπ\|y\|²/L}ψ₀)(w)\|²` exactly, so the picture summed over all positions is off by at most `(m/ħt)·(∫\|ψ₀\|²)^{1/2}(∫\|y\|⁴\|ψ₀\|²)^{1/2}`, and tends to it with no moment condition | `norm_sq_wave_eq`, `far_field_error`, `far_field_error_gas`, `tendsto_far_field` (`FarField`) | proved; no interactions |
| Plancherel's theorem for the Fourier integral of a function in `L¹ ∩ L²` | `fourier_toLp_ae`, `integral_norm_sq_fourier` (`FarField`) | proved |
| **Ideal gas released from a harmonic trap**: every level, and so a gas with any occupation of the levels, keeps its shape exactly, stretched by `√(1 + ωᵢ²t²)`. With the Bose occupation this holds at every temperature, condensate included | `scaled_solves`, `released_solves`, `norm_sq_released`, `gasDensity_eq`, `width_released`, `boseGas_released` (`TrapRelease`) | proved; no interactions, **no semiclassical approximation** |
| Classical atoms: `Var x(t) = Var x + 2t Cov(x,v) + t² Var v`; averages over `x(t)/t` give the velocity distribution up to `K·E\|x\|/t`; any distribution `F(E)` in a trap only changes its scale; a thermal cloud is Gaussian with `σᵢ² = (k_BT/m)(1/ωᵢ² + t²)` and ends up round | `variance_flight`, `velocity_error`, `cloudDensity_eq`, `thermal_density`, `tendsto_thermal_ratio` (`Ballistic`) | proved; no collisions |
| **Released condensate**: `n_TF(x/b)/(b₁b₂b₃)` with the velocity `(ḃᵢ/bᵢ)xᵢ` obeys the equations of an ideal fluid when `b̈ᵢ = ωᵢ²/(bᵢb₁b₂b₃)`, and `√n e^{iS}` satisfies the Gross-Pitaevskii equation up to **exactly** the quantum pressure | `continuity`, `euler`, `gross_pitaevskii_residual` (`CondensateExpansion`) | proved inside the cloud; hypotheses: the Gross-Pitaevskii equation is the starting point, and the quantum pressure is dropped with no estimate of its effect |
| These scaling equations have one solution, for all times and in any dimension, with `∑(ḃᵢ/ωᵢ)² = 2(1 - 1/∏bⱼ)`; the interaction energy `(2/7)μN` ends up as motion | `exists_isScaling`, `IsScaling.unique`, `IsScaling.sum_sq_eq`, `IsScaling.exists_velocity` (`ScalingEquations`), `kinetic_energy`, `tendsto_kinetic_energy` (`CondensateExpansion`) | proved; same hypotheses for the energies |
| **The aspect ratio inverts**: for any two axes with different frequencies, however close, the cloud is shorter along the tight axis until one time `t₁` and longer ever after, with a final ratio above one | `IsScaling.inversion`, `IsScaling.limit_ratio` (`ScalingEquations`), `condensate_inversion`, `condensate_final_ratio` (`CondensateExpansion`) | proved from the scaling equations, with no expansion in the aspect ratio |

## Building

```
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
```

## Licence

Apache 2.0, see [LICENSE](LICENSE).
