# Bose condensation in a harmonic trap

Cool a gas of bosons in a trap, and below a certain temperature a finite share of all the atoms sits in one single level, the lowest. The reason is a lack of room: at a given temperature, all the other levels together can hold only so many atoms.

$$\frac{N_0}{N}\;\longrightarrow\;1-\left(\frac{T}{T_c}\right)^{3}\qquad (T\le T_c)$$

$$k_BT_c=\hbar\left(\frac{N\,\omega_1\omega_2\omega_3}{\zeta(3)}\right)^{1/3}\approx 0.94\,\hbar\bar\omega\,N^{1/3}$$

$N_0$ of the $N$ atoms are in the lowest level, $\omega_1,\omega_2,\omega_3$ are the trap frequencies, $\bar\omega$ is their geometric mean, and $\zeta(3)=1+\tfrac1{2^3}+\tfrac1{3^3}+\dots\approx1.202$. The arrow is the limit of many atoms. Above $T_c$ the share tends to zero.

The mass drops out. A million atoms in a 100 Hz trap condense below about 450 nK, where $k_BT$ is still 94 times the spacing of the levels. So this is not the ordinary freezing-out that sets in when $k_BT$ falls below the first gap.

{{chart.html}}

## How it follows

1. **Levels.** An atom with $n_i$ quanta along axis $i$ has the energy $E_0+\sum_i\hbar\omega_i n_i$. Measured from the lowest level $E_0$, in units of $k_BT$:

   $$\varepsilon_n=\sum_i x_i n_i,\qquad x_i=\frac{\hbar\omega_i}{k_BT}$$

   These are the only energies that an atom in the trap can have: {`exists_energy_eq`}, for every square-integrable solution, in any number of dimensions.

2. **Atoms in each level.** In equilibrium at the chemical potential $\mu$, a level holds on average

   $$\frac{1}{e^{(E-\mu)/k_BT}-1}=\frac{z\,e^{-\varepsilon_n}}{1-z\,e^{-\varepsilon_n}}$$

   with $z=e^{(\mu-E_0)/k_BT}<1$. The lowest level, $\varepsilon=0$, holds $z/(1-z)$, which has no upper limit as $z\to1$. The weights $e^{-(E-\mu N)/k_BT}$ behind this are the ones with the largest entropy: {`HarmonicTrap.entropy_le`} and {`hasSum_mean_occupation`}, for $T>0$ and $\mu<E_0$.

3. **The other levels fill up.** Expand in powers of $z$ and sum over the levels, one geometric series for each axis:

   $$N_{\rm ex}(z)=\sum_{k\ge1}z^k\left(\prod_i\frac1{1-e^{-kx_i}}-1\right)$$

   This grows with $z$, yet at $z=1$ it is still finite. Call that value $N_{\rm sat}(T)$. It depends on the trap and the temperature, not on how many atoms there are, so the rest have only one place to go:

   $$N_0\;\ge\;N-N_{\rm sat}(T)$$

   Proved for any number of atoms, not only in the limit, in two or more dimensions: {`hasSum_excited`}, {`excited_le_saturated`}, {`condensed_ge`}.

4. **How much room there is.** For $k_BT\gg\hbar\omega_i$ each factor is close to $1/(kx_i)$, which leaves $\sum_k 1/k^3$:

   $$N_{\rm sat}(T)\approx\zeta(3)\,\frac{(k_BT)^3}{\hbar^3\omega_1\omega_2\omega_3}$$

   Textbooks usually replace the sum over levels by an integral here. The proof does not: it takes the limit of the sum itself, {`tendsto_saturated`}.

5. **The critical temperature.** $T_c$ is where the room just equals $N$. Below it the other levels hold the share $N_{\rm sat}/N=(T/T_c)^3$, and the lowest level has what is left. This is the main result, {`tendsto_condensedFraction`}: in a fixed trap in $d\ge2$ dimensions, at a fixed $\tau=T/T_c>0$, the share tends to $\max(0,1-\tau^d)$ as $N\to\infty$.

6. **Fewer atoms, lower $T_c$.** The next term, $\frac1{1-e^{-y}}=\frac1y+\frac12+\dots$, gives the other levels slightly more room, so a finite cloud has to be colder:

   $$1-\frac{T_c(N)}{T_c}\approx0.73\,\frac{\omega_{\rm mean}}{\bar\omega}\,N^{-1/3}$$

   Here $\omega_{\rm mean}$ is the arithmetic mean of the three frequencies. That this is the leading term is {`tendsto_relative_shift`}, and {`shift_three_error`} bounds its error at a given $N$ once $\sum_i\hbar\omega_i\le0.8\,k_BT_c$.

## What is assumed

- **No interactions.** Real atoms act on each other, which moves $T_c$ by a further amount that is not included here.
- **Equilibrium means largest entropy.** Step 2 starts from the principle that the gas has the largest entropy for its mean energy and mean number of atoms. That a real gas gets there is not proved. $N$ is that mean number.
- **A definition for finite $N$.** A finite gas has no sharp transition. $T_c(N)$ is defined here as the temperature at which the other levels, when full, hold exactly $N$ atoms.
- **Two or more dimensions.** In one dimension the sum in step 4 would be $\sum_k1/k$, which has no finite value, and these results do not cover that case.
