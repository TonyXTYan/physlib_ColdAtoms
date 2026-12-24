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
| Anisotropic harmonic trap in `d` dimensions, made of Physlib's one-dimensional oscillators: product waves solve the stationary equation with `E = ∑ (nᵢ + 1/2)ħωᵢ` | `HarmonicTrap`, `wave_tise` (`Trap/Levels`) | proved |
| **These are all the levels**: any square-integrable solution of `Hψ = Eψ`, even in the weak sense, is a finite sum of product waves with energy `E`; the product waves are complete in `d` dimensions; the solutions with energy `E` form a space whose dimension is the number of `n` with that energy, so the count below includes every level with its multiplicity | `ae_zero_of_orthogonal_prod` (`Trap/Completeness`), `weak_solution_eq`, `exists_energy_eq`, `finrank_stationary`, `numLevels_eq_sum_finrank` (`Trap/AllLevels`) | proved; no condition on the slope of `ψ`, only that it is square integrable |
| **Number of levels below `E`**: `(E - E₀)³ ≤ 6ħ³ω₁ω₂ω₃ · N(E) ≤ (E + E₀)³` with `E₀` the lowest energy, so `N(E)/E³ → 1/(6ħ³ω₁ω₂ω₃)`; the same in any dimension | `numLevels_three_bounds`, `tendsto_numLevels_three`, `numLevels_ge`, `numLevels_le`, `tendsto_numLevels` (`Trap/Levels`) | proved |
| Round trap: `(N+1)(N+2)/2` levels with `N` quanta (from physlib_QuantumMechanics), `(N+1)(N+2)(N+3)/6` with at most `N` | `ncard_shell_three`, `six_mul_numLevels_round` (`Trap/Levels`) | proved |
| Bose occupation of one level from the weights `e^{-nx}`, `x = (E - μ)/kT`: mean `1/(eˣ - 1)`, variance `n̄(1 + n̄)`; between `e^{-x}` and `1/x`, with the limits of few and many atoms | `mean_occupation`, `variance_occupation`, `exp_neg_lt_bose`, `bose_lt_inv`, `inv_sub_half_lt_bose`, `tendsto_bose_mul_exp`, `tendsto_mul_bose` (`BoseGas/Occupation`) | proved; the weights are derived in the next rows |
| **States of identical bosons**: amplitudes of `N` atoms that do not change under relabelling are exactly the functions of the occupation numbers, and the energy acts as `∑ nᵢεᵢ` | `occupation_eq_iff`, `byOccupation`, `byOccupation_energy` (`BoseGas/ManyBosons`) | proved; no interactions |
| **Grand canonical weights** `e^{-(E - μN)/k_BT}/Z`: the one distribution over all states of the gas with the largest entropy at given mean energy and mean number; they are the probabilities of Physlib's canonical ensemble for the energy `E - μN` | `entropy_le_gibbs`, `eq_gibbs_of_entropy_ge` (`BoseGas/MaximumEntropy`), `HarmonicTrap.entropy_le`, `probability_eq_gibbs` (`BoseGas/GrandCanonical`) | proved; the principle of largest entropy is the starting point, and `β`, `μ` are taken to exist for the given means |
| **Product over levels**, also for infinitely many: `Z = ∏ᵢ 1/(1 - e^{-xᵢ})`, finite when the Bose occupations have a finite sum; occupations of different levels are independent and one level has the weights `e^{-nx}`; mean number and mean energy are sums over levels | `hasProd_partitionSum`, `levels_independent`, `hasSum_one_level`, `hasSum_mean_cost` (`BoseGas/OccupationStates`), `HarmonicTrap.hasSum_mean_number` (`BoseGas/GrandCanonical`) | proved |
| **Detailed balance**: with factors `1 + n` for the final levels, collisions `1 + 2 ⇄ 3 + 4` that conserve energy run equally fast both ways; **and only** the Bose occupation has this property | `detailed_balance`, `eq_bose_of_balance` (`BoseGas/Occupation`) | proved; converse for continuous `n(E) > 0` on `E ≥ 0` |
| Ideal Bose gas in a trap, `d ≥ 2`: atoms in excited levels `= ∑ₖ zᵏ(∏ᵢ 1/(1 - e^{-kħωᵢ/k_BT}) - 1)`, finite even at `z = 1` (saturation); each `N > 0` fixes one fugacity | `hasSum_excited`, `excited_le_saturated`, `existsUnique_fugacity` (`BoseGas/TrapCondensation`) | proved; no interactions |
| Saturated number: `N_ex · ∏ (ħωᵢ/k_BT) → ζ(d)` when `k_BT` is large compared with every `ħωᵢ` | `tendsto_excited`, `tendsto_saturated` (`BoseGas/TrapCondensation`, `BoseGas/CriticalTemperature`) | proved; **the sum over levels is not replaced by a density of states** |
| **Condensed fraction**: `N` atoms at `T = τT_c(N)` in a fixed trap have `N₀/N → max(0, 1 - τᵈ)` as `N → ∞`, so `1 - (T/T_c)³` in space | `tendsto_condensedFraction`, `tendsto_condensed` (same files) | proved; no interactions |
| Critical temperature `k_BT_c = ħ(N∏ωᵢ/ζ(d))^{1/d}`: factor `√6/π` in the plane, between `0.940` and `0.941` in space | `criticalTemp`, `criticalTemp_pow`, `criticalTemp_two`, `criticalTemp_three_bounds`, `zetaSum_three_bounds` (`BoseGas/CriticalTemperature`, `BoseGas/ZetaSum`) | proved |
| **Next term of the saturated number**: `N_sat = ζ(d)/∏xᵢ + ζ(d-1)∑xᵢ/(2∏xᵢ) + …` with `xᵢ = ħωᵢ/k_BT`, for `d ≥ 3`; in space, at every temperature, correct up to `(∑xᵢ)²/∏xᵢ` from below and the same times `3/4 + log(1 + 1/x_min)/4` from above | `tendsto_excited_second`, `excited_three_ge`, `excited_three_le` (`BoseGas/SaturatedNumber`) | proved from the sum over levels; `d = 2`, where a logarithm appears, is not treated |
| **Critical temperature of `N` atoms**, defined as the one temperature at which the full excited levels hold exactly `N`: for `d ≥ 3` it lies below the large-cloud value by an energy that tends to `ζ(d-1)/(2dζ(d)) ∑ħωᵢ`, a relative shift `ζ(d-1)/(2ζ(d)^{1-1/d}) (ω_mean/ω_geom) N^{-1/d}`, with the number `0.726` to `0.729` in space | `existsUnique_saturated`, `finiteCriticalTemp`, `tendsto_shift`, `tendsto_relative_shift`, `shift_coefficient_three` (`BoseGas/FiniteNumberShift`) | proved; a finite gas has no sharp transition, so this **definition** is a choice, and the condensed fraction at it tends to zero (`tendsto_condensedFraction_finite`); no interactions |
| The same in space for finite `N`: once `A = ∑ħωᵢ ≤ (4/5)k_BT_c^∞`, the critical temperature is lower than `T_c^∞`, and the leading shift is correct up to `A²/(2k_BT_c^∞) (1 + log(1 + k_BT_c^∞/ħω_min)/4)` | `finiteCriticalTemp_lt`, `shift_three_error` (`BoseGas/FiniteNumberShift`) | proved; no interactions, whose own shift is not included |
| **Thomas-Fermi profile** `n = max(0, μ - V)/g` in an anisotropic trap: the only minimiser of `∫ (Vn + ½gn²)` at fixed `N`, and any other density costs at least `½g∫(n - n_TF)²` more | `energy_ge`, `ae_eq_of_energy_le`, `potential_add_density` (`Condensate/ThomasFermi`) | proved for the energy without its kinetic term; the next row bounds the error |
| **Error of the Thomas-Fermi energy**: with `δ = ħ²(ω₁² + ω₂² + ω₃²)/μ²`, proportional to `(Na/a_ho)^{-4/5}`, the lowest Gross-Pitaevskii energy lies between `𝓔_TF` and `𝓔_TF (1 + 21δ log(1 + 1/δ))/(1 - 15δ/2)²`, so their ratio tends to one as `Na/a_ho → ∞`; a wave with energy `𝓔_TF + η` has `½g∫(\|φ\|² - n_TF)² ≤ η` | `gpGround_ge`, `gpGround_le`, `density_error`, `minimiser_density_error`, `tendsto_energy_ratio` (`Condensate/ThomasFermiError`, `Condensate/SmoothedProfile`) | proved; upper bound for `δ < 2/15`; that the lowest value is reached is not proved |
| Its radii `Rᵢ = √(2μ/m)/ωᵢ`, `N = (8π/15)(μ/g)R₁R₂R₃`, `μ = (ħω̄/2)(15Na/a_ho)^{2/5}`, energy `(5/7)μN` | `integral_density`, `chemicalPotential_eq`, `chemicalPotential_pow`, `energy_density`, `energy_parts` (`Condensate/ThomasFermi`) | proved; same energy; `g = 4πħ²a/m` is a definition here, derived for two atoms in `Scattering/` |
| **Gross-Pitaevskii energy from many atoms**: `N` bosons in one state `ψ` with a pair interaction `w` have the energy `N(∫((ħ²/2m)\|∇ψ\|² + V\|ψ\|²) + ((N-1)/2)∬w\|ψ\|²\|ψ\|²)`; when the range of `w` goes to zero at fixed `g = ∫w`, this tends to the Gross-Pitaevskii energy of `√N ψ` with coupling `g(N-1)/N` | `manyEnergy_product`, `tendsto_pairEnergy`, `tendsto_manyEnergy` (`Condensate/ManyAtoms`) | proved; hypothesis: all atoms are in one state. `g = ∫w` is the Born value, not `4πħ²a/m` |
| Lowest energy of `N` atoms: at most that of the best product state, for `V, w ≥ 0` | `groundEnergy_le`, `groundEnergy_div_le` (`Condensate/ManyAtoms`) | proved; that it is **no lower** for many weakly interacting atoms is stated as `MeanFieldLimit`, not proved and not used |
| **Stationary Gross-Pitaevskii equation**: a twice differentiable state of lowest energy at fixed `N` solves `-(ħ²/2m)Δφ + Vφ + g\|φ\|²φ = μφ` everywhere, with `μ = (∫((ħ²/2m)\|∇φ\|² + V\|φ\|² + g\|φ\|⁴))/N` | `hasDerivAt_gpEnergy`, `stationary_of_minimiser` (`Condensate/GrossPitaevskii`) | proved; that a minimiser exists and is twice differentiable is assumed |
| Time-dependent equation `iħ∂ₜψ = Hψ`, with `H` the gradient of the energy: `e^{-iμt/ħ}φ` solves it, and it **conserves the number of atoms and the energy** | `stationary_solves`, `number_conserved`, `energy_conserved` (`Condensate/GrossPitaevskii`) | proved for smooth solutions that fall off faster than `\|x\|⁻ᵈ`; hypothesis: atoms that start in one state stay in one state |
| **Linearised equation as a derivative**: `e^{-iμt/ħ}(√n + sφ)` misses the Gross-Pitaevskii equation by exactly `sLφ + O(s²)`; Bogoliubov waves solve it up to `O(s²)`, uniformly in space and time | `residual_disturbed`, `hasDerivAt_residual`, `wave_iff`, `spectrum`, `residual_wave_le` (`Condensate/Linearised`) | proved in any dimension |
| **Pair Hamiltonian from the many-atom Hamiltonian**: with `a₀ = c₀ + √(nΩ)` and `μ = gn`, `H - μN = -gn²Ω/2 + H₂ + g√(n/Ω)H₃ + (g/2Ω)H₄` exactly, and `H₂` is one pair Hamiltonian for each `±k` plus the condensate mode | `contact_element`, `hamiltonian_displace`, `quadratic_eq`, `quadratic_diagonal` (`Condensate/PairHamiltonian`) | proved; finitely many momenta, contact interaction |
| What Bogoliubov drops: at most `g√(n/Ω)‖H₃v‖ + (g/2Ω)‖H₄v‖` on a state `v`, so it vanishes as `Ω → ∞` at fixed density | `error_le`, `tendsto_error` (`Condensate/PairHamiltonian`) | proved for each fixed state above the coherent condensate; that the true ground state is of this kind is not proved |
| **Bogoliubov spectrum** `E(k) = √(ε(ε + 2gn))` of a uniform condensate, from the linearised Gross-Pitaevskii equation and from the pair Hamiltonian by `α = ua + vb†` | `linearised_iff`, `bdg_nontrivial_iff`, `diagonalise` (`Condensate/Bogoliubov`) | proved; both starting points are derived in the rows above |
| Its limits: `E² = (ħck)² + ε²`, `E/ħk → c = √(gn/m)`, `E - ε → gn`; Landau's critical velocity is `c`; attraction makes `0 < ħ²k² < 4m\|g\|n` unstable | `energy_eq_sound`, `tendsto_sound`, `tendsto_free`, `landau`, `unstable_iff` (`Condensate/Bogoliubov`) | proved |

### Two-atom scattering and the coupling

| Result | Lean | Status |
|---|---|---|
| Radial equation `u'' = (mV/ħ² - k²)u` for a potential that may jump: a solution exists, value and slope at one point fix it, and it depends continuously on the potential with an explicit bound | `isRadialWave_wave`, `IsRadialWave.unique`, `abs_wave_sub_wave_le` (`Scattering/RadialWave`) | proved; hypothesis: `V` is bounded and measurable outside an optional hard core, zero beyond a range `R` |
| Two atoms in space with centre of mass at rest: `Ψ = u(r)/r` solves `-ħ²/2m (Δ₁ + Δ₂)Ψ + VΨ = (ħ²k²/m)Ψ` | `laplacian_radial`, `two_atom_equation` (`Scattering/TwoAtoms`) | proved where `V` is continuous |
| **Scattering length** `a`: beyond the range the zero-energy wave is `∝ r - a`, and `a` is the only such number; the wave is flat at a resonance | `u_zero_eq`, `eq_scatteringLength`, `u_zero_resonance` (`Scattering/ScatteringLength`) | proved |
| Repulsion: `core ≤ a ≤ R` and `a` is at most its Born value; Born approximation `a(λ)/λ → ∫ s²(mV/ħ²) ds` for a weak potential of either sign | `core_le_scatteringLength`, `scatteringLength_le_range`, `scatteringLength_le_born`, `tendsto_born` (same file) | proved |
| Phase shift and s-wave amplitude exist and are unique; `Im f = k\|f\|²`, `σ ≤ 4π/k²` | `u_eq_sin`, `phaseShift_unique`, `eq_amplitude`, `im_amplitude`, `crossSection_le` (`Scattering/LowEnergy`) | proved; only the s-wave is treated |
| **Low energy**: `k cot δ → -1/a`, `f → -a`, `σ → 4πa²` (`8πa²` for identical bosons); at a resonance `k²σ → 4π` | `tendsto_k_cot`, `tendsto_amplitude`, `tendsto_crossSection`, `tendsto_crossSection_bosons`, `tendsto_crossSection_resonance` (same file) | proved |
| Hard sphere `a = R`; square well `a = R - tan(qR)/q` with resonances at `qR = (n + 1/2)π`, `a → ∓∞` on the two sides of the first; square barrier `a = R - tanh(κR)/κ`, a hard sphere as `κ → ∞` | `hardSphere_scatteringLength`, `well_scatteringLength`, `well_resonance_iff`, `tendsto_well_below`, `tendsto_well_above`, `barrier_scatteringLength`, `tendsto_barrier` (`Scattering/Examples`) | proved |
| **The coupling, first way**: `∫ V ψ₀ d³x = 4πħ²a/m` exactly, `ψ₀` the zero-energy pair wave that is `1` far away; with a hard core, the same number from the flux of `∇ψ₀`; `g ≤ ∫ V d³x` for repulsion, equal to first order in `V` | `integral_potential_mul_pairWave`, `coupling_eq_integral`, `flux_pairWave`, `coupling_le_integral`, `tendsto_coupling_born` (`Scattering/Coupling`) | proved for two atoms |
| **The coupling, second way**: in a sphere of radius `L` the s-wave levels of a pair shift by `g\|φₙ(0)\|²` up to terms smaller than `1/L³`, for `g = 4πħ²a/m` and no other `g`, hard core or not | `exists_levels`, `tendsto_level_shift`, `tendsto_energy_sub_contact`, `eq_coupling_of_tendsto` (`Scattering/PairLevels`) | proved for two atoms; **that a gas of many atoms may be described by the same contact term stays a hypothesis** |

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
