# Dissipation on a lattice

Date 27 December 2026. Awaiting review.

- The discrete gradient in `Simulation/DissipativeStep` uses the mean of the two site densities for the cubic potential, even though the hopping term uses the mean of the two fields. This is the choice that gives the exact difference of the quartic energy.
- The feedback takes its input from the net currents at the mean field. The continuity equation proves that this is the rate of density change in an exact step. The energy defect remains computable before the implicit solve has converged.
- The second-order accuracy bound applies to a separate scalar linear equation. The nonlinear result controls the account of energy, with no claim of convergence of the trajectory.
