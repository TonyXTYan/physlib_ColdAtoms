# Why the force at rest can hide a friction error

Two equal opposing beams give zero force on an atom at rest. The first thing to compare is therefore the **slope** of the force as the atom starts moving. Two models can agree on the photon counts at rest and predict different cooling rates.

Take the linewidth $\Gamma$ as the angular frequency unit. Write $d=\Delta/\Gamma$ for laser detuning, $u=kv/\Gamma$ for the Doppler shift, and $s=2(\Omega/\Gamma)^2$ for the saturation of one beam. Positive velocity is along the forward beam. Red light has $d<0$.

## Two beams on distinct transitions

A forward photon gives the atom momentum $\hbar k$. A backward photon takes the same amount away. In a three-level atom let each beam drive a different excited state. With $g=\Omega/(2\Gamma)$ the rotating-frame Hamiltonian is

$$
\frac{H}{\hbar\Gamma}=\begin{pmatrix}
0 & g & g \\
g & -(d-u) & 0 \\
g & 0 & -(d+u)
\end{pmatrix}.
$$

Both excited states decay independently to the ground state. For prescribed velocity the stationary density matrix is unique and positive by {`VAtom.stationary_unique`} and {`VAtom.steady_pos`}. Let $p_+$ and $p_-$ be its excited populations. Each transition replaces its own spontaneous losses in the steady state. Assuming zero mean emission recoil gives $F_{\rm Bloch}=\hbar k\Gamma(p_+-p_-)$. The difference has a closed formula in {`VAtom.imbalance`}.

A simpler model gives each beam a Lorentzian response. The other beam adds saturation with a weight that decreases with their frequency separation $2u$ in the atom's frame. With $r=s/2$ the common saturation and force are

$$
B=2r+\frac{2r}{1+16u^2/(1+2r)},
$$

$$
\frac{F_{\rm rate}}{\hbar k\Gamma}=
\frac{r}{1+B+4(d-u)^2}-\frac{r}{1+B+4(d+u)^2}.
$$

At rest both descriptions give the same individual rates by {`VAtom.at_rest`}. At nonzero detuning the ratio of the friction coefficients is

$$
\frac{\alpha_{\rm rate}}{\alpha_{\rm Bloch}}=1+\frac{r(r-2)}{1+4r+4d^2}.
$$

For $s=1$ and $d=-1/2$ the ratio is $13/16$, an underestimate of $18.75\%$. For $s=1/2$ and $d=-1$ that ratio is $89/96$. The rate model predicts about $7.3\%$ less friction. The sign of the error changes at $s=4$ by {`VAtom.slope_bias`} and {`VAtom.underestimate_iff`}.

There is also a guarantee for the whole force curve. The proof bounds the common multiplier after factoring out $du$.

$$
|F_{\rm rate}-F_{\rm Bloch}|\le s\,|F_{\rm Bloch}|.
$$

This holds at every detuning and velocity, including force zeros. For $s=0.01$ the error is at most one per cent of the force at each speed. No smaller coefficient of $s$ works universally by {`VAtom.force_error`} and {`VAtom.sharp_constant`}. The proof of sharpness first lets the speed tend to zero and then takes $d=-r$ as the light fades.

The same stationary solution is fixed by the full two-jump channel, as proved by {`VAtom.fixed`} and {`VAtom.unique_stationary`}. When the two laser shifts coincide, only the bright combination couples to the ground state. Its total population equals the two-level excitation at the enhanced drive by {`VAtom.bright_population`}.

## Six beams at the centre of a trap

Adding four transverse beams changes the saturation and the emission recoil. Here the model assumes a line shape with shared saturation. Each beam at rest contributes $R=\Gamma s/(2A)$ photons per unit time, with $A=1+6s+4d^2$. At low velocity its pair gives the force $-\alpha v$ with $\alpha=-8\hbar k^2s d/A^2$. The error in this linear approximation is at most one per cent of the nonlinear rate force when $3000u^2\le A$, by {`Doppler.one_percent`}. This compares two expressions within the six-beam model. The previous bound concerned the accuracy of a two-beam model against a three-level atom.

For emission in an isotropic direction the mean squared direction cosine is $1/3$. Along one axis, two beams contribute absorption noise and all six contribute emission noise. Freezing the recoil rate at rest and retaining linear drag gives the balance law

$$
\frac{d\langle p^2\rangle}{dt}=(\hbar k)^2\left(2R+\frac{6R}{3}\right)
-\frac{2\alpha}{m}\langle p^2\rangle.
$$

With red detuning and positive intensity, $\langle p^2\rangle/m$ approaches the equilibrium value $k_BT=\hbar\Gamma A/(-8d)$ exponentially, as shown by {`Doppler.relaxation_eq`} and {`Doppler.relaxation_tendsto`}. At the best detuning $\Delta_*=-\Gamma\sqrt{1+6s}/2$, the excess over the minimum vanishes quadratically.

$$
k_BT-\frac{\hbar\Gamma}{2}\sqrt{1+6s}
=\frac{\hbar(\Delta-\Delta_*)^2}{-2\Delta}.
$$

This is {`Doppler.energy_gap`}. The Doppler limit $\hbar\Gamma/2$ is approached as $s$ tends to zero from above. Switching the beams off removes the damping as well as the noise, so the balance equation at zero light alone cannot predict a temperature.

## What recoil can tell us about photon noise

Write $q=\hbar k$ and let $N$ be the number of completed scattering cycles. Assume a fixed direction distribution during the observation. Conditional on $N=n$, let the axial kicks each have mean $m$, variance $v$ and zero covariance between different kicks. There are $n$ diagonal terms in the second moment and $n(n-1)$ ordered off-diagonal terms. Summing first over kicks and then over counts gives

$$
\operatorname{Var}(\Delta p) = v\,\mathbb E[N] + m^2 \operatorname{Var}(N).
$$

See {`Doppler.Recoil.conditional_second`} and {`Doppler.Recoil.sum_second`}. Two cases show why the direction matters.

- **Six balanced beams.** Absorption contributes $q^2/3$ along an axis and isotropic emission contributes another $q^2/3$. Since $m=0$, {`Doppler.Recoil.balanced_second`} needs just the mean count, even if the variance of $N$ is infinite. At rest the total rate $6R$ is the radiative jump rate of a single two-level emitter with $\Omega=\Gamma\sqrt{3s}$, by {`Doppler.rest_jump`}. Thus the diffusion is $4q^2 R$ without a Poisson assumption. Here diffusion means the recoil contribution to $d\langle p^2\rangle/dt$. It is twice the coefficient of $\partial_p^2 f$ in the Fokker–Planck equation.
- **One travelling wave.** Here $m=q$ and $v=q^2/3$. Divide the variance by $q^2\mathbb E[N]$ for positive mean. The result is $4/3+Q$, where $Q=\operatorname{Var}(N)/\mathbb E[N]-1$, by {`Doppler.Recoil.one_beam_variance`}. A sub-Poisson count reduces the directed impulse noise.

There is also an endpoint term in the mean optical force. With a plane wave switched on at time zero, write $p_e$ for the excited population and $R_e(t)=\Gamma p_e(t)$. By {`Doppler.impulse_eq`},

$$
\int_0^T F_{\rm drive}(t)\,dt
=q\left[p_e(T)-p_e(0)+\int_0^T R_e(t)\,dt\right].
$$

The difference in population accounts for net absorptions whose excitation is still stored at the endpoint. The variance calculation above concerns completed cycles. It leaves the endpoint fluctuations out.

For a moving atom the six-beam prescription uses an effective saturation $B$ in each shifted line. {`Doppler.axial_jump`} writes the axial force as the difference of the two stationary jump rates at $\Delta\mp\Gamma u$, weighted by $qs/B$. This identifies precisely where the shared-saturation approximation enters.

## Which setting cools fastest?

The coldest setting at fixed brightness and the fastest setting at a fixed target temperature answer different questions. In a linear cooling model the decay rate of an error in $\langle p^2\rangle$ is $2\alpha/m$. To maximise it one can choose both intensity and detuning.

Write $\theta=k_BT/(\hbar\Gamma)$ and $a=\alpha/(\hbar k^2)$. Eliminating brightness gives the identity in {`Doppler.tradeoff`},

$$
2\theta-1-12a\theta^2=\frac{(2d+1)^2}{-4d}.
$$

The right-hand side is nonnegative for red light. It vanishes only at $d=-1/2$. For that detuning, set $s=(2\theta-1)/3$ to attain any target $\theta>1/2$. The largest possible friction at this temperature is

$$
a_{\max}(\theta)=\frac{2\theta-1}{12\theta^2}
=\frac1{12}\left(1-\frac{(\theta-1)^2}{\theta^2}\right).
$$

If the target is only an upper limit on temperature, choose the smaller of that target and $\theta=1$. This gives the unique fastest setting by {`Doppler.cap_optimum`} and {`Doppler.cap_unique`}. With no temperature restriction the maximum is at $s=1/3$ per beam. The energy then approaches $\hbar\Gamma$ with time constant $6m/(\hbar k^2)$ by {`Doppler.fastest_relaxation`}. This optimises small-velocity relaxation, leaving the initial capture of fast atoms as a separate question.

## How long can we use the rate at rest?

A completed cycle with absorption and emission direction cosines $c_a,c_e$ changes the Doppler shift by

$$
\delta u=\frac{\hbar k^2}{m\Gamma}(c_a-c_e).
$$

Suppose $\hbar k^2/(m\Gamma)\le 1/4500$ and the atom starts at rest. After 75 cycles even perfectly aligned kicks can only reach $|u|=1/30$. Leaving this interval, even briefly, takes at least 76 cycles by {`Doppler.Recoil.exit_subset`}. This counts all scattered photons, including ones missed by the detector. The shift is held fixed between kicks.

Write $p_n(t)=\Pr[N(t)\ge n]$ and measure time in lifetimes. If the instantaneous intensity is bounded by $\Lambda$, the flow into level $n+1$ is at most $\Lambda$ times the probability of being at level $n$,

$$
p'_{n+1}(t)\le \Lambda[p_n(t)-p_{n+1}(t)].
$$

This is the assumption needed on the count law. {`Doppler.Recoil.flux_of_intensity`} derives it from the forward equation with a bounded rate that may depend on the path. Comparing one level at a time, using the integrating factor $e^{\Lambda t}$, gives the Poisson upper bound in {`Doppler.Recoil.BoundedFlux.le_poisson`}. The waiting times may be correlated.

With the intensity capped at one, the chance of any excursion in 50 lifetimes is bounded by

$$
1-e^{-50}\sum_{j=0}^{75}\frac{50^j}{j!}<0.000372.
$$

The Poisson expression is attained at constant unit rate with all kicks maximal and aligned, by {`Doppler.Recoil.unit_rate_witness`} and {`Doppler.Recoil.benchmark_range`}. The witness couples one-time count distributions using one uniform variable. It verifies the forward equation, leaving the joint distribution of actual waiting times open. To bound any record event, first bound its probability **jointly with staying in range**, then add $0.000372$ by {`Doppler.Recoil.benchmark_record_sharp`}. This step uses no independence between the record and the kicks.

### Updating six-beam rates during a run

In the stationary six-beam model each kick changes the axial scattering rates $R_+,R_-$ and the common transverse rate $R_\perp$. Even the four transverse beams see a different saturation because the axial beams have moved off their line. The total rate $R_{\rm tot}$ and the heating term $D$ in $d\langle p^2\rangle/dt$ are given by {`Doppler.moving_moment`},

$$
R_{\rm tot}=R_++R_-+4R_\perp,\qquad
D=(\hbar k)^2(R_++R_-+R_{\rm tot}/3).
$$

Here $D$ assumes isotropic emission. The work term $2pF$ is separate. Set $\hbar=k=\Gamma=1$ and choose the fastest linear setting $d=-1/2$, $s=1/3$. The rate at rest is $1/4$ and the heating is $1/6$. For $u^2\le 1/24$, {`Doppler.rate_correction`} and {`Doppler.heating_correction`} give

$$
0\le \frac23 u^2-(4R_{\rm tot}-1)\le 3u^4,\qquad
0\le u^2-(6D-1)\le 5u^4.
$$

Throughout $|u|\le 1/30$ the relative errors are at most $1/1350$ in rate and $1/900$ in heating, both relative to rest. The difference between $F$ and $-u/12$ is at most $|F|/540$ by {`Doppler.cooling_window`}.

Before cycle 76 the total rate stays below $0.2502$. Stopping the count at 76 therefore gives a Poisson comparison with mean $12.51$ over 50 lifetimes, even if the rate increases later. {`Doppler.Recoil.CoolingRun.exit`} bounds the chance of any excursion by $10^{-33}$.

For the expected count, use the square of the stopped count $M(t)=\min(N(t),76)$. Its expectation satisfies $\mathbb E[M(t)^2]\le \Lambda t+(\Lambda t)^2$ with $\Lambda=0.2502$ by {`Doppler.Recoil.JumpLaw.stopped_second`}. Before the threshold, $R_{\rm tot}-1/4\le u^2/6$ and $|u|\le (2/4500)M(t)$. Combining this with the global bound in {`Doppler.moving_cap`} on the exceptional paths gives

$$
\mathbb E[R_{\rm tot}(t)]\le
\frac14+\frac{(2/4500)^2}{6}\left[\Lambda t+(\Lambda t)^2\right]+10^{-33}.
$$

Integrating this bound to time 50 and using $R_{\rm tot}\ge 1/4$ before the threshold puts the expected count within $0.0001$ of $12.5$ by {`Doppler.Recoil.CoolingRun.mean_sharp`}. These last estimates use instantaneous stationary scattering at the current speed. A coherently driven atom with a transient excited population needs its own intensity bound.

## Can a missed recoil imitate shelving?

Keep a travelling wave on for 50 lifetimes. Record bright photons in the first and last 20, and leave a gap of ten during which the atom can emit and move unobserved. An empty pair has zero clicks in both live gates. An atom in a long-lived dark state can easily give such a record. A two-level atom that accelerates out of resonance might also give one.

For a two-level atom at rest take $d=-1/2$, $\Omega/\Gamma=1$, detection efficiency $1/2$ and an independent background rate $\Gamma/100$. A missed photon gives the same recoil as a detected one. A background event gives none. Take the dimensionless recoil $\hbar k^2/(m\Gamma)\le 1/4500$. Use axial emission cosines $+1,0,-1$ with probabilities $1/6,2/3,1/6$. These weights reproduce the first two axial moments of isotropic emission.

The [combined proof](https://github.com/TonyXTYan/physlib_ColdAtoms/raw/f8ae72456877a1961d3285aa75f9e70e2b20df25/laser-cooling/quiet-windows/physlib-quiet-windows.zip) evolves the internal density matrix at each momentum. Below level 76 the same weighted trace decays throughout a live gate. The contribution of all trajectories reaching the high levels is bounded by {`Doppler.Recoil.record_of_tail`}. The probability of an empty pair therefore satisfies

$$
p_0 \le (23/15)^2 e^{-5.2} + 0.000372 < 0.0134.
$$

The full proof allows unbounded momentum. The state in any bin below a numerical cutoff is unchanged on enlarging the grid, because the forward absorption and subsequent emission never reduce the axial momentum. With bins 0 through 304 the probability of any count event changes by less than $4\times10^{-31}$ on removing the cutoff. This bound concerns the grid. Numerical integration and the choice of emission cosines have separate errors.

Now compare a fixed shelving atom with $(\Omega/\Gamma)^2=25/12$, dark branching fraction $1/100$ and return rate $\Gamma/100$. Its stationary mean equals that of the fixed two-level reference, 2.7 registered counts per gate. The stationary dark population alone gives a probability at least $(25/99)e^{-0.9}>0.1026$ of an empty pair. Motion can change the mean of the travelling-wave reference.

Prepare 60 independent pairs. Flag shelving when three or more pairs are empty. Each conditional error is below 4.683% under these two source models. The atom keeps its state across the two gates of a pair. The [empty-pair comparison](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/f8ae72456877a1961d3285aa75f9e70e2b20df25/laser-cooling/quiet-windows/data/quiet-windows.png) shows the effect of the gap. The [recoil comparison](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/f8ae72456877a1961d3285aa75f9e70e2b20df25/laser-cooling/quiet-windows/data/moving-recoil.png) distinguishes the time-dependent travelling-wave calculation from the six-beam stationary-rate estimate above.

## Reproduce the examples

For the two-gate test, extract the [shelving archive](https://github.com/TonyXTYan/physlib_ColdAtoms/raw/f8ae72456877a1961d3285aa75f9e70e2b20df25/laser-cooling/quiet-windows/physlib-quiet-windows.zip), enter `physlib-quiet-windows/` and run `python3 verify.py --exact-only`. The README gives the full Lean and numerical checks. For a file of 60 count pairs with header `first,second`, run `python3 classify.py pairs.csv`.

After extracting the earlier cooling project, change into `physlib-driven-atom/`. Run `python3 verify.py --exact-only` to check the example fractions without installing Lean. For a temperature ceiling of three quarters in natural units, try `python3 design.py --cap 3/4 --lifetimes 100`. This gives saturation $1/6$ per beam, dimensionless friction $2/27$ and a total rate of $\Gamma/6$. See the [reference tables](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/16dd5c7c7d15b5631c672c3b2d9b8d0d7e21a092/laser-cooling/driven-atom/data) and [checksums](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/16dd5c7c7d15b5631c672c3b2d9b8d0d7e21a092/laser-cooling/driven-atom/SHA256SUMS).
