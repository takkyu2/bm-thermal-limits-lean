# Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Verification](Verification.md)

This document summarizes the mathematical architecture of the Lean 4.36.0
proofs for all 15 comparison targets in the `Thermal` namespace. The formal
development divides cleanly into two parts: the open-box static-island no-go
theorem (6 targets, 17 modules) and the microscopic periodic dimer
counterexample (9 targets, 133 additional modules).

## 1. Open-box static-island no-go theorem

### 1.1 Finite-volume Lehmann conventions and frame invariance

In [`Thermal/Statement.lean`](../Thermal/Statement.lean) and
[`Thermal/Spectral.lean`](../Thermal/Spectral.lean), a finite system in
zero-field energy coordinates with eigenvalues $E : \iota \to \mathbb{R}$ and
current matrix $J$ has positive-frequency transition weight

$$
\mathrm{strength}(\beta, a, b, j) = \pi\thinspace \frac{e^{-\beta a} - e^{-\beta b}}{b - a}\thinspace \lvert j \rvert^2.
$$

For $\beta > 0$ and $a < b$, `Thermal.bright` shows strict positivity is
equivalent to $j \ne 0$. To handle arbitrary degenerate eigenspaces without
fixing a basis, `Change.raw_eq` proves unitary invariance of `raw β E J f` for
any test function $f : \mathbb{R} \to \mathbb{R}$ (including singleton
indicators `point x`): a unitary overlap $U$ intertwining $\mathrm{diag}(E)$
and $\mathrm{diag}(D)$ couples equal energies only, so pointwise entry
multiplication by a function of $(E_j, E_i)$ commutes with conjugation and
preserves the Hilbert–Schmidt inner product.

For a tensor sum of Hamiltonians and currents (`plusE`, `plusJ`),
[`Thermal/Product.lean`](../Thermal/Product.lean) proves exact additivity of
the normalized response (`tensor_response`): off-diagonal transitions act on at
most one factor, while the spectator factor contributes its partition function.
Under the single-patch splitting assumption `Splits` (a field-independent
unitary factorization across all site-dependent Peierls profiles $a$),
[`Thermal/Split.lean`](../Thermal/Split.lean) differentiates at $a = 0$ and
zeros the probe on the isolated box to prove `Splits.remove`: the full
normalized response splits additively into the isolated box response plus the
exterior response with the box masked out.

### 1.2 Full-Gibbs patch insertion and tiling multiplicity

In [`Thermal/Gibbs.lean`](../Thermal/Gibbs.lean), if two finite Hermitian
matrices satisfy $\lVert K - K' \rVert \le c$, scalar convexity of
$x \mapsto e^{-\beta x}$ applied to the doubly stochastic squared overlap
matrix $\lvert U_{ij} \rvert^2$ gives $Z(K) \le e^{\beta c} Z(K')$ without
operator monotonicity of the exponential (`gibbs_compare`). In a `LocalBox` of
uniform parameter $r$, overwriting a finite subset $T \subseteq S$ of static
labels modifies at most $\lvert T \rvert r$ local words, changing the
zero-field Hamiltonian norm by at most $2 \lvert T \rvert r^2$
([`Thermal/Patch.lean`](../Thermal/Patch.lean)). Summing over the at most
$\lvert A \rvert^{\lvert T \rvert}$ preimages against any nonnegative
exterior-dependent weight $g$ gives `Thermal.thermal_patch`
([`Thermal/Insert.lean`](../Thermal/Insert.lean)) with explicit constant

$$
\mathrm{cost}(A, T, r, \beta) = \lvert A \rvert^{\lvert T \rvert} \exp\!\bigl(2 \beta \lvert T \rvert r^2\bigr).
$$

Given arbitrary disjoint embedded copies $e_i$ of a probe family $B$ inside a
finite `LocalBox` controlled by patch embeddings $(p_i, w)$, iterating
`Splits.remove` one copy at a time (without assuming simultaneous factorization
or independence across copies) and taking the full Gibbs trace yields
`Thermal.packed_line` ([`Thermal/Copies.lean`](../Thermal/Copies.lean)). Tiling an open square of
side $L + 1 \ge p + 1$ with $\lfloor (L + 1)/(p + 1) \rfloor^2 \ge (L + 1)^2 / [4(p + 1)^2]$
disjoint squares of side $p + 1$ ([`Thermal/Grid.lean`](../Thermal/Grid.lean))
produces a uniform positive lower bound on $\nu_{\beta, L}(\lbrace x \rbrace)$
for every $x \in S_\beta = \mathrm{active}(M, \beta)$.

### 1.3 Contact sum rule, tightness, and the gap-or-poles dichotomy

Differentiating the uniform Peierls family $K(t \mathbf{1}) = \sum_u e^{-\mathrm{i} t d_u} H_u$
twice at $t = 0$ yields $J(\mathbf{1}) = \mathrm{i}[K, X]$ and the finite-volume
contact sum rule `Thermal.contact_rule`
([`Thermal/Words.lean`](../Thermal/Words.lean),
[`Thermal/Moment.lean`](../Thermal/Moment.lean)), together with the second
moment via the double commutator $[J, [K, J]]$. Using the uniform norm,
displacement, and noncommutation-graph degree bounds $r$,
[`Thermal/Bounds.lean`](../Thermal/Bounds.lean) and
[`Thermal/SumRule.lean`](../Thermal/SumRule.lean) bound the area-normalized
total optical mass by $\frac{\pi}{2} r^4$ and the second moment by
$4 \pi r^8$, giving uniform tail decay and weak relative compactness
(`Thermal.optical_bulk`, [`Thermal/Mass.lean`](../Thermal/Mass.lean),
[`Thermal/Tight.lean`](../Thermal/Tight.lean)).

In [`Thermal/Islands.lean`](../Thermal/Islands.lean) and
[`Thermal/Poisson.lean`](../Thermal/Poisson.lean), closed-singleton upper
semicontinuity preserves every bright line as a positive atom in every weak
accumulation point $\mu$, while open-set lower semicontinuity shows that the
open complement of $\overline{S_\beta}$ has zero $\mu$-mass (including
$`(-\infty, 0)`$). Hence $\mathrm{supp}(\mu) \cap (0, \infty) = \overline{S_\beta} \cap (0, \infty)$.
If $(0, \delta)$ avoids $S_\beta$, uniform separation of the Poisson kernel
from $\mathrm{supp}(\mu) \setminus \lbrace 0 \rbrace$ forces
$A_\mu(\omega, \eta) \to 0$ on $(0, \delta)$ (`inside_gap`); otherwise every
$(0, \delta)$ contains an atom $x$ where $A_\mu(x, \eta) \ge \mu(\lbrace x \rbrace)/(\pi \eta) \to +\infty$
(`atom_pole`). Both alternatives exclude a finite strictly positive pointwise
DC limit (`Thermal.theorem_islands`).

## 2. Periodic dimer torus and positive-temperature spectrum

### 2.1 Microscopic encoding, gauge invariance, and row reduction

[`Thermal/Edge.lean`](../Thermal/Edge.lean) proves `Thermal.M_edges`: the map
`physical : Bool × Spin → Edge` is a bijection onto the 32 states of each
positively oriented edge (two hard-core charged endpoint orbitals and three
neutral spins), recovering the edge charge $k = n_L + n_R$, the first order
parameter $X_1 = (n_R - n_L) s_1 s_2 s_3$, the good-edge occupation
$n_R = (1 + \prod_{c=0}^3 s_c)/2$, and the exact spin-flip action on good edges.
In [`Thermal/Phase.lean`](../Thermal/Phase.lean), every Peierls phase profile
$\theta$ satisfies $\mathrm{twist}(\mu, a, \theta) = U_\theta \thinspace \mathrm{ringH}(\mu, a) \thinspace U_\theta^\dagger$
with $U_\theta = \exp(\mathrm{i}\sum_i \theta_i n_{R,i})$. Hence the twisted
partition function is independent of $\theta$ in every cut sector, the static
free energy is constant, and the static stiffness vanishes identically
(`Thermal.M_twist`). Differentiating along uniform fields yields the physical
current and contact operators, while tensor additivity over the $L$ measured
rows, $L$ dark perpendicular rows, and dark diagonal vertex sector reduces the
per-area torus measure to a single row divided by $L$ (`Thermal.M_volume`) and
verifies the unprojected positive-frequency polarization formula
(`Thermal.M_polarization`, [`Thermal/Polarization.lean`](../Thermal/Polarization.lean)).

### 2.2 Frozen-spin alphabet, periodic row cutting, and fragment domination

In [`Thermal/Hold.lean`](../Thermal/Hold.lean) and
[`Thermal/Mixture.lean`](../Thermal/Mixture.lean), adjoining an inert four-spin
coordinate per edge and swapping it with the physical spin on bad edges exposes
the frozen bad-edge spins as a 32-letter static alphabet with exact $16^L$
cancellation in both numerator and partition function. Changing $m$ letters
shifts the row Hamiltonian norm by at most $68 m$
([`Thermal/RowBounds.lean`](../Thermal/RowBounds.lean)), giving conditional
insertion lower bound $p_m = 32^{-m} e^{-68 \beta m}$ and good-run upper bound
$q^\ell$ with $q = 1 - p_1 < 1$ ([`Thermal/Force.lean`](../Thermal/Force.lean)).

Whenever at least one cut is present, [`Thermal/Cyclic.lean`](../Thermal/Cyclic.lean)
through [`Thermal/Pieces.lean`](../Thermal/Pieces.lean) partition the good
sites uniquely into maximal runs bounded by frozen bad-edge spins (allowing the
left and right cuts to coincide), factoring the row Hamiltonian and polarization
additively across all fragments (with the uncut all-good ring handled
separately). For any fragment (or uncut ring) of length $\ell$ with arbitrary
diagonal potential $V$, [`Thermal/Inverse.lean`](../Thermal/Inverse.lean) and
[`Thermal/SegmentBound.lean`](../Thermal/SegmentBound.lean) prove
`Thermal.M_fragment`:

$$
[\Pi, [H, \Pi]] = F,
\qquad
\int E^{-2}\thinspace d\nu_{\mathrm{frag}}(E) \le \pi \beta \ell^2,
\qquad
\nu_{\mathrm{frag}}(\mathbb{R}) \le 2\pi \ell.
$$

Summing over lengths weighted by $q^\ell$ yields a single finite dominating
measure $\Lambda = \sum_{\ell \ge 1} q^\ell \sum_{a, b} \nu_{\ell, a, b}$ with
finite inverse-square moment and a summable uncut-ring remainder
$r_L = 72^2 \pi \beta L^4 q^L$ ([`Thermal/Stage.lean`](../Thermal/Stage.lean),
[`Thermal/HotUpper.lean`](../Thermal/HotUpper.lean),
[`Thermal/HotTight.lean`](../Thermal/HotTight.lean)). Every bulk accumulation
point $\nu$ at fixed $\beta > 0$ obeys $\nu \le \Lambda$, forcing concentration
on the countable temperature-independent set $C_\mu$ of bright fragment lines,
$D(\nu) = 0$, $\int E^{-2}\thinspace d\nu(E) < \infty$, and
$\nu((0, \Omega]) = o_\beta(\Omega^2)$ ([`Thermal/Little.lean`](../Thermal/Little.lean)).
Conversely, fixing an $(\ell + 2)$-site static pattern (selecting one fixed
assignment of the unused inert spins on the $\ell$ good sites) gives
$\nu(\lbrace s \rbrace) \ge p_{\ell+2}\thinspace \nu_{\ell, a, b}(\lbrace s \rbrace) > 0$
for every $s \in C_\mu$ ([`Thermal/Pattern.lean`](../Thermal/Pattern.lean),
[`Thermal/Lights.lean`](../Thermal/Lights.lean)). Finally, the dyadic Poisson
comparison $P_t(y) \le \frac{3}{4} P_{2t}(y)$ for $\lvert y \rvert \ge 3t$
combined with the Lebesgue differentiation theorem for singular measures proves
$A_\nu(\omega, \eta) \to 0$ for Lebesgue-almost every $\omega$
([`Thermal/Dyadic.lean`](../Thermal/Dyadic.lean),
[`Thermal/AlmostEvery.lean`](../Thermal/AlmostEvery.lean),
[`Thermal/Thermal.lean`](../Thermal/Thermal.lean), giving `Thermal.M_thermal`).

## 3. Joint cooling limit via defect density and Majorana chains

On a single row, each bad edge raises the on-site energy by at least $9$ while
losing at most $2$ Ising bonds and $4$ flips, giving $\rho(H_a) \ge \rho(H_\varnothing) + 3 \lvert a \rvert$
for every state $\rho$ ([`Thermal/Defect.lean`](../Thermal/Defect.lean)).
Jensen's inequality on the $32^L$-dimensional row trace gives the variational
bound

$$
\mathbb{E}\bigl[\rho(H_\varnothing) + 3\lvert a \rvert\bigr] \le \sigma(H_\varnothing) + \frac{L \log 32}{\beta}
$$

for every good-sector state $\sigma$ ([`Thermal/Entropy.lean`](../Thermal/Entropy.lean)),
bounding the defect density by $\log(32)/(3\beta)$.

[`Thermal/Wire.lean`](../Thermal/Wire.lean) through
[`Thermal/Seam.lean`](../Thermal/Seam.lean) introduce Jordan–Wigner Majorana
operators $\chi_0, \dots, \chi_{2L-1}$ on each good chain and diagonalize both
the antiperiodic (NS) and periodic (R) quadratic Hamiltonians
$Q_s = \sum_v 4 \sin(\pi v / L)\thinspace (d_v^\dagger d_v - \tfrac{1}{2})$,
differing from the periodic spin chain only at the seam bond by norm at most
$2$. Constructing the four-chain NS product vacuum $`\sigma_*`$ directly by
trace-halving over CAR projections ([`Thermal/Car.lean`](../Thermal/Car.lean)
through [`Thermal/Strand.lean`](../Thermal/Strand.lean)) and inserting $`\sigma_*`$
into the variational bound controls the low-energy fermionic occupation density
$`\frac{1}{L}\mathbb{E}\sum_v \rho(d_{cv}^\dagger d_{cv}) \to 0`$ as
$(\beta, L) \to (\infty, \infty)$ with arbitrary relative rates
([`Thermal/Occupy.lean`](../Thermal/Occupy.lean),
[`Thermal/Low.lean`](../Thermal/Low.lean)).

Writing $`O_i = 2 n_{R, i} - 1 = \prod_c X_{ci}`$ on good sites, the even optical
moments equal $`\frac{\pi}{8L}\mathbb{E}\rho([O, \mathrm{ad}_{H_a}^{2k+1} O])`$
([`Thermal/NestGap.lean`](../Thermal/NestGap.lean),
[`Thermal/GibbsMoment.lean`](../Thermal/GibbsMoment.lean)). On any interior
window free of defects and the seam, expressing the nested commutator as an
even Majorana polynomial and contracting $`b_m`$ to the right via Cauchy–Schwarz
proves convergence of every local expectation to the infinite-volume NS vacuum
contraction limit without assuming Wick's theorem at positive temperature
([`Thermal/Front.lean`](../Thermal/Front.lean) through
[`Thermal/ColdAvg.lean`](../Thermal/ColdAvg.lean)). Spatial averaging over all
$L$ sites and the factorial operator-norm bound
$`\lVert [O, \mathrm{ad}_{H_a}^n O_i] \rVert \le 160^{n+1}(n + 1)!`$ yield uniform
moment bounds $`M_k = \frac{\pi}{8} 160^{2k+2}(2k + 2)!`$, uniform integrability
of $\cosh(t \omega)$ for $\lvert t \rvert \le 1/640$, uniqueness of the
moment-determined limiting measure by analytic continuation of the
moment-generating function, and both joint convergence of `opticalM μ β n` and
convergence of every `ThermalSelection` (`Thermal.M_cooling`,
[`Thermal/Cap.lean`](../Thermal/Cap.lean) through
[`Thermal/Cooling.lean`](../Thermal/Cooling.lean)).

## 4. Reference vacuum, Cauchy determinants, and Barnes products

Choosing the reference seam sign to match the finite-volume NS vacuum parity
$p = \pm 1$ ([`Thermal/Parity.lean`](../Thermal/Parity.lean) through
[`Thermal/VacLight.lean`](../Thermal/VacLight.lean)) places every nonzero
spin-flip transition from the NS vacuum into the R sector with exact positive
gap $\delta_L = 2 \tan(\pi/(4L))$ and excitation energy
$\delta_L + \sum_{k \in T} 4 \sin(\pi k/L)$, yielding a $\mu$-independent
discrete reference sequence converging weakly to $\nu_{\mathrm{cold}}$.
Real orthogonal spin-translation operators enforce the four-chain momentum
selection rule $\prod_c \prod_{k \in T_c} e^{2\pi \mathrm{i} k / L} = 1$,
with vacuum translation signs canceling fourfold
([`Thermal/RealVac.lean`](../Thermal/RealVac.lean) through
[`Thermal/Raising.lean`](../Thermal/Raising.lean)).

For each color, exterior-algebra Laplace expansion and the Majorana conjugator
$K = \prod_j \chi_{2j+1}$ prove $\lVert B_T(0) \rVert_{\mathrm{HS}}^2 = \lvert \det D \rvert$
without assuming invertibility ([`Thermal/Wedge.lean`](../Thermal/Wedge.lean)
through [`Thermal/Entries.lean`](../Thermal/Entries.lean)). Because the two
complex zero-mode choices have opposite R parity, adding their signed
determinants before taking the modulus gives a single Cauchy determinant times
$\sqrt{2}$:

$$
P_L(S) = \sqrt{2}\left\lvert \det_{i, j} \frac{z_{u_i}}{L(z_{u_i} - z_{v_j})} \right\rvert.
$$

Evaluating the Cauchy determinant in chord lengths
([`Thermal/CauchyDet.lean`](../Thermal/CauchyDet.lean) through
[`Thermal/Single.lean`](../Thermal/Single.lean)) separates the log vacuum factor
$\log p_L = \log P_L(\varnothing)$ into $\frac{1}{2}\log 2 + \log D_L^{\mathrm{C}}$
plus a smooth grid correction converging to $-\frac{1}{4}\log(2/\pi)$
([`Thermal/Smooth.lean`](../Thermal/Smooth.lean) through
[`Thermal/Curve.lean`](../Thermal/Curve.lean)). Wallis bounds
$\frac{1}{4(n+1)} \le r_n \le \frac{1}{4n}$ for $r_n = \log[\pi(n + 1/2) b_n^2]$
([`Thermal/Wallis.lean`](../Thermal/Wallis.lean),
[`Thermal/Flat.lean`](../Thermal/Flat.lean)) prove
$L^{1/4} D_L^{\mathrm{C}} \to \mathcal{A} \in (0, \infty)$ and
$L p_L^4 \to 2\pi \mathcal{A}^4$, while summing the telescoping identity for
$q_k(1/2) + q_k(-1/2)$ proves `Thermal.M_amplitude`:
$\mathcal{A} = G(1/2) G(3/2)$ directly from the canonical Weierstrass product
([`Thermal/Barnes.lean`](../Thermal/Barnes.lean)). For all $1 \le n$ with $2n \le L$,
[`Thermal/Factor.lean`](../Thermal/Factor.lean) and
[`Thermal/FactorBound.lean`](../Thermal/FactorBound.lean) give
$\log w_L(n) = \log(b_n^2 / 2) - C_0(n/L) - S_0(n/L) + O(n/L^2)$ uniformly in
the number of excitations.

## 5. Four-color strict partitions and low-frequency optical density

For four-tuples of strict partitions $p = (p_1, p_2, p_3, p_4)$ with weight
$W(p) = \prod_{c=1}^4 B(p_c)$ and total size $\lvert p \rvert = n$, an explicit
partial-fraction residue identity gives nonnegative down/up transition rates
satisfying detailed balance and exact normalization
$\sum_{\lvert p \rvert = n} W(p) = b_n$
([`Thermal/Residue.lean`](../Thermal/Residue.lean) through
[`Thermal/FlowSum.lean`](../Thermal/FlowSum.lean)). Inserting the largest part
last yields the one-sided monotonicity inequality
$\sum_{i \in P} D_i(P) f(i) \le \sum_{i \in P} i f(i)$ for increasing $f$,
so every product $F$ of colored power sums of total degree $d$ obeys
$`(n + 1 - d)\thinspace \mathbb{E}_{n+1} F \le (n + 1)\thinspace \mathbb{E}_n F`$,
making $`\mathbb{E}_n F / (n + 1 - d)^d`$ antitone for $n \ge d$ and hence
convergent ([`Thermal/PartPower.lean`](../Thermal/PartPower.lean),
[`Thermal/PowerLimit.lean`](../Thermal/PowerLimit.lean)). Encoding $p$ as an
empirical probability measure $`\rho_p`$ on $`Y = \lbrace 1, 2, 3, 4 \rbrace \times [0, 1]`$
(preserving color mass at $u = 0$), Stone–Weierstrass establishes weak
convergence of the laws of $`\rho_p`$ to a unique limit $`\mathcal{P}_*`$, and of
independent pairs to $`m = \mathcal{P}_* \otimes \mathcal{P}_*`$
([`Thermal/PolySpan.lean`](../Thermal/PolySpan.lean) through
[`Thermal/ShapeLaw.lean`](../Thermal/ShapeLaw.lean)).

Passing along the subsequence $L = 8M$ (justified by full-sequence convergence),
any excitation of energy below $1$ splits into small-momentum modes $`p_c`$ and
modes $`L - q_c`$ near $\pi$ satisfying $`8(\lvert p \rvert + \lvert q \rvert) < L`$,
so the momentum congruence collapses to exact level equality
$\lvert p \rvert = \lvert q \rvert = n \le M$
([`Thermal/Bare.lean`](../Thermal/Bare.lean) through
[`Thermal/Placement.lean`](../Thermal/Placement.lean)). Expressing the four-color
weight as $p_L^4 W(p) W(q) \exp(\Psi(s, z) + O(n/L^2))$ with jointly continuous
$\Psi$ on $[0, 1/8] \times \mathcal{P}(Y)^2$ and $\Psi(0, z) = 0$
([`Thermal/PartFactor.lean`](../Thermal/PartFactor.lean) through
[`Thermal/PairKernel.lean`](../Thermal/PairKernel.lean)), representing the sum
over $1 \le n \le M$ as a step integral on $(0, 1/8]$ and applying dominated
convergence ([`Thermal/Envelope.lean`](../Thermal/Envelope.lean) through
[`Thermal/Profile.lean`](../Thermal/Profile.lean)) gives

$$
\int f\thinspace d\nu_{\mathrm{cold}} = \sigma_0 \int_0^{1/8} \int_{\mathcal{P}(Y)^2} v(t, z)\thinspace f(e(t, z))\thinspace e^{\Psi(t, z)}\thinspace dm(z)\thinspace dt
$$

with $\sigma_0 = (\pi/4)(2\pi \mathcal{A}^4)(1/\pi) = \frac{\pi}{2}\mathcal{A}^4$.
Since $\partial_t e(t, z) = j(t, z) \ge 4\pi$ and $e(1/8, z) > 1$, compact
inversion $e(r(\omega, z), z) = \omega$ yields the globally continuous strictly
positive density

$$
g(\omega) = \sigma_0 \int_{\mathcal{P}(Y)^2} \frac{v(r(\omega, z), z)}{j(r(\omega, z), z)}\thinspace e^{\Psi(r(\omega, z), z)}\thinspace dm(z)
$$

with $g(0) = \sigma_0$, identifying $\nu_{\mathrm{cold}}\vert_{(-\infty, 1)}$
with $g(\omega)\mathbf{1}_{(0, 1)}(\omega)\thinspace d\omega$
([`Thermal/InverseScale.lean`](../Thermal/InverseScale.lean) through
[`Thermal/LowRep.lean`](../Thermal/LowRep.lean)).

Finally, [`Thermal/LineTest.lean`](../Thermal/LineTest.lean) and
[`Thermal/RealBoundary.lean`](../Thermal/RealBoundary.lean) establish
`Boundary ν_cold ω (g ω)` for every $\omega \in (0, 1)$, `BandDC ν_cold σ_0`,
and `PointDC ν_cold σ_0`. Since $\nu_{\mathrm{cold}}((a, b)) > 0$ for every
nonempty $(a, b) \subseteq (0, 1)$ while every thermal bulk limit $\nu_\beta$
is concentrated on the $\beta$-independent set $C_\mu$, weak lower
semicontinuity on open sets forces $C_\mu$ to be dense in $(0, 1)$, refuting
`PointDC ρ v` at every positive temperature and every bulk limit $\rho$, while
continuity of $\nu_{\mathrm{cold}}$ at $0$ and $\Omega \in (0, 1)$ passes weak
cooling convergence to the band averages $b_{\nu_\beta}(\Omega) \to b_{\nu_{\mathrm{cold}}}(\Omega)$,
completing `Thermal.M_counterexample`
([`Thermal/WeakBand.lean`](../Thermal/WeakBand.lean),
[`Thermal/Orders.lean`](../Thermal/Orders.lean),
[`Thermal/Counterexample.lean`](../Thermal/Counterexample.lean)).
