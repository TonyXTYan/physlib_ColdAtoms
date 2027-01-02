# From a single pair to a collision coefficient

Prepare a boson and a fermion in two plane waves in a periodic cube of side $L$. What is the probability that, after time $t$, the two atoms have exchanged momentum? Sum the exact probabilities of the retained nonzero transfers and divide by $t$. Call this rate $\Gamma$. The total probability is at most one, so $\Gamma\leq 1/t$ by {`exactRate_mem`}. Waiting longer in the same box cannot by itself give a positive limiting rate.

Instead, let the box grow, increase the observation time and keep more outgoing modes. Write the contact coupling as $\varepsilon g$, where $g=2\pi\hbar^2 a/\mu$, $a$ is the scattering length and $\mu$ is the reduced mass. At relative speed tending to $v$, {`tendsto_exactRate_spectral_of_count`} gives

$$\frac{L^3}{\varepsilon^2}\,\Gamma \longrightarrow 4\pi a^2 v.$$

The factor $L^3$ accounts for the density of one partner in the box. Dividing by $\varepsilon^2$ extracts the coefficient of the leading transition probability. The result includes $v=0$.

## Why the outer time integral matters

The first Dyson correction is a sum over free intermediate modes. Write $\Delta$ for a mode's energy relative to the incident state. Its integrated phase has magnitude bounded by

$$P_t(\Delta)=\min\left(\frac{t}{\hbar},\frac{2}{|\Delta|}\right),\qquad P_t(0)=\frac{t}{\hbar}.$$

A second application of the interaction sends each of the orthonormal transfer modes to the same vector. This follows from momentum conservation and the constant contact matrix element in {`contact_modes_rankOne`}. The contributions can interfere.

To retain cancellation during the remaining time integral, project onto an eigenstate of the full Hamiltonian. If its energy gap is $y$, the projection involves the difference of the integrated phases at $y$ and $\Delta$. The bound on that difference contains $|y-\Delta|$. The eigenvalue equations turn this factor times the overlap into a matrix element of the interaction. This also works when the energies coincide.

The estimate in {`pairStateError_spectral_sq_le`} separates a fixed interval about the incident energy from the rest of the spectrum. Near the incident energy one counts lattice sites in thin shells with {`transferGap_count_le`}. Far away one uses squared phase bounds. For a large momentum transfer these fall as the inverse fourth power of its length, which is summable in three dimensions.

## The error at finite time

Write $E$ for the norm of the state error after the first Dyson correction. In fixed units, {`eventually_pairErrorCost_le`} gives constants $C_1,C_2$ independent of the box such that eventually

$$\frac{L^3 E^2}{t\varepsilon^2}\leq C_1\varepsilon^2(Q+\log t)^2+\frac{C_2}{t}.$$

The left side controls the squared error. The rate also contains an interference term, accounted for in {`spectral_totalRate_le`}.

Take positive masses, $L,t,Q\to\infty$, $t^2/L\to0$, and $\varepsilon$ eventually nonzero with $\varepsilon(Q+\log t)\to0$. Include every nonzero transfer of wave number at most $Q$. The number of labels, counting zero once, divided by $(LQ)^3$ must remain bounded. The rounded cube meets both requirements.

An upper bound on the relative speed and a common bound on the normalised count give a quantitative estimate. For sufficiently large $Q$, sufficiently small $|\varepsilon|(Q+\log t)$, $t\geq\max(1,\hbar)$, $2\pi/L\leq1$ and $t^2/L\leq1$, {`exists_spectralRate_error_le`} gives

$$\left|\frac{L^3}{\varepsilon^2}\Gamma-4\pi a^2v\right|
\leq C\left(\frac{t^2}{L}+\frac{1}{\sqrt t}+|\varepsilon|(Q+\log t)\right).$$

Here $v$ is the speed in the given box. The constant $C$ works for every allowed pair. For a range of observation times $[r,t]$, use the latest time in the first and last terms and the earliest time in the middle term. As $r$ also tends to infinity, {`tendsto_exactRate_spectral_uniform`} gives a common error tolerance over that whole interval, including all smaller nonzero coupling scales of either sign.

## Examples

- For $L=n^3$ and $t=Q=n$, the choice $\varepsilon=-1/n^2$ works by {`tendsto_spectral_velocities_rpow`}. The earlier bound in {`tendsto_coherentCost_power_iff`} fails to vanish for these same scales when $g\ne0$.
- For prescribed times satisfying the mesh condition, take $Q=\log t$ and $\varepsilon=c/(\log t)^2$ with $c\ne0$. See {`tendsto_spectral_velocities_log_sq`}.
- Given a growing box and any eventually nonzero $\varepsilon\to0$, multiply positive time and cut-off factors by $\min(L^{1/4},1/\sqrt{|\varepsilon|})$. See {`tendsto_spectral_velocities_growth`}.

These are sufficient conditions for a weak coupling limit. Whether a particular error bound goes to zero does not decide what the exact dynamics do at fixed nonzero coupling.
