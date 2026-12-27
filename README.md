# Thermal Collapse of Continuous Zero-Temperature Optical Conductivity in Two Dimensions

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves two
complementary results on the optical conductivity of two-dimensional quantum
lattice systems in the full grand-canonical Gibbs trace, showing that positive
low-frequency absorption at zero temperature—even with matching band-averaged
and pointwise real-axis DC limits—does not imply a pointwise real-axis DC
conductivity at positive temperature, and that cooling and shrinking the
frequency band need not commute.

Set the lattice spacing, elementary charge, $\hbar$, and Boltzmann constant to
one, and write $\beta = 1/T > 0$ for the inverse temperature. An optical
spectrum is represented as a finite Borel half-measure $\nu$ on $\mathbb{R}$
(`Spectrum := FiniteMeasure ℝ`) storing the positive-frequency conductivity
weight $\lambda = \nu\vert_{(0, \infty)}$ together with half of any atom at
zero frequency (and zero mass on $`(-\infty, 0)`$). Reflection across zero
recovers the symmetric two-sided optical measure, with Drude weight,
positive-frequency band average, and Lorentzian-broadened absorption

$$
D(\nu) = \frac{2}{\pi}\thinspace \nu(\lbrace 0 \rbrace),
\qquad
b_\nu(\Omega) = \frac{\nu((0, \Omega])}{\Omega},
\qquad
A_\nu(\omega, \eta) = \int \bigl[P_\eta(\omega - x) + P_\eta(\omega + x)\bigr]\thinspace d\nu(x),
$$

where $P_\eta(x) = \eta / [\pi(x^2 + \eta^2)]$ ($\eta > 0$). A finite
pointwise real-axis boundary value at $\omega$ means a finite limit
$\lim_{\eta \downarrow 0} A_\nu(\omega, \eta) = v$ (`Boundary ν ω v`); a
finite pointwise real-axis DC conductivity (`PointDC ν v`) requires finite
boundary values $f(\omega)$ at **every** frequency $\omega$ in some right
neighborhood $(0, \delta)$ together with $\lim_{\omega \downarrow 0} f(\omega) = v$.

## Main results

**1. Open-box static-island no-go theorem ([`Thermal.theorem_islands`](Challenge.lean#L526)).**
Consider a planar family of finite-range lattice Hamiltonians (`Plane A Q r`)
indexed by open rectangles of cells with a finite nonempty conserved label
alphabet $A$ and a fixed finite nonempty local quantum basis $Q$ per cell,
summed over the full grand-canonical Gibbs trace over all label sectors without
post-selection. Assume uniform bounds on the total number of charge-transfer terms
($m \le r\lvert S \rvert$), operator norms, charge displacements, degree of the
graph of potentially noncommuting terms, and label-site degree (`LocalBox`),
together with the single-patch isolation hypothesis (`Islands`): for every finite open rectangle $B$ and internal label
array $\tau$, there exists a finite square pattern $w$ containing a translated
copy of $B$ such that, at every translate inside any larger open square and for
every exterior label completion, a field-independent unitary identification
factors the **entire** site-dependent Peierls family as
$K_B(\tau, a\vert_B) \otimes 1 + 1 \otimes K_{\mathrm{ext}}(a\vert_{B^c})$
(absorbing any field-independent energy shift into $K_{\mathrm{ext}}$).

Let $S_\beta$ (`active M β`) be the set of strictly positive transition
energies occurring with nonzero current matrix element in some finite open
rectangle and some label block. Then at every fixed $\beta > 0$:

* the area-normalized open-square optical half-measures admit at least one weak
  accumulation point (`optical_bulk`), and
* every weak bulk accumulation point $\mu$ retains every bright finite-box line
  as a strictly positive atom and has positive-frequency support equal to the
  closure of those lines:

$$
\mu(\lbrace x \rbrace) > 0 \quad (x \in S_\beta),
\qquad
\mathrm{supp}(\mu) \cap (0, \infty) = \overline{S_\beta} \cap (0, \infty).
$$

Consequently, either an open gap opens immediately above zero frequency
(`Gap μ`, where $A_\mu(\omega, \eta) \to 0$ throughout the gap) or positive
atoms accumulate at zero (`Accumulating μ`, where $A_\mu(\omega, \eta) \to +\infty$
arbitrarily close to zero). In either case, **no finite strictly positive
pointwise real-axis DC conductivity exists** (`∀ v > 0, ¬ PointDC μ v`).

**2. Microscopic periodic dimer counterexample and non-commuting limits ([`Thermal.M_counterexample`](Challenge.lean#L659)).**
On periodic $L \times L$ square tori ($L = n + 3 \ge 3$), consider a single
fixed finite-range periodic Hamiltonian (`torusM μ L`) with nearest-neighbor
interactions in the edge sector and an independent diagonal vertex sector, at
spin coupling $J = 1$ and chemical potential $1/2 < \mu < 2/3$ (`InWindow μ`)
with no extra hopping: diagonal vertex variables
$(n, A, B, C_{xx}, C_{xy}, C_{yy})$ together with positively oriented edges each carrying two hard-core charged endpoint orbitals
($k = n_L + n_R \in \lbrace 0, 1, 2 \rbrace$) and three neutral spins ($32$
physical states per edge, bijectively parameterized by a bad-edge flag and four
logical spins in [`M_edges`](Challenge.lean#L542)). Good edges ($k = 1$) carry
four transverse spin-flip fields coupled to nearest-neighbor Ising bonds along
each row and column; bad edges ($k \in \lbrace 0, 2 \rbrace$) freeze all four
flips and leave frozen neutral spins that act as boundary fields on adjacent
good segments. The full Gibbs trace sums over all vertex states, all 32 states
of every edge, and both coordinate axes.

Because bad edges induce boundary fields on finite segments, periodic row
cutting is proved directly without invoking the open-box theorem. Every static
Peierls phase profile is removable by a diagonal unitary conjugation, so the
static free energy is identically independent of the phase field and the static
stiffness vanishes identically ($\Upsilon = 0$, [`M_twist`](Challenge.lean#L561)).
Writing $\nu_{\beta, L}$ (`opticalM μ β n`, $L = n + 3$) for the area-normalized
optical half-measure along the measured axis and $\beta \mapsto \nu_\beta$ for
**any** selection of fixed-temperature weak bulk accumulation points
(`ThermalSelection μ u`, without assuming uniqueness of the fixed-temperature
volume limit):

* **Fixed positive temperature ([`M_thermal`](Challenge.lean#L586)):** for every
  $\mu \in (1/2, 2/3)$, bulk accumulation points exist at every $\beta > 0$, and
  there is a single countable set $C_\mu \subset (0, \infty)$—independent of
  $\beta$ and of the choice of bulk accumulation point, and **dense in
  $(0, 1)$**—such that every bulk accumulation point $\rho$ at every $\beta > 0$
  is concentrated on $C_\mu$ ($\rho(C_\mu^c) = 0$) with strictly positive mass
  and divergent boundary value $A_\rho(x, \eta) \to +\infty$ at every
  $x \in C_\mu$, zero Drude weight $D(\rho) = 0$, finite inverse-square moment
  $\int x^{-2}\thinspace d\rho(x) < \infty$, quadratic infrared depletion
  $\rho((0, \Omega]) = o_\beta(\Omega^2)$, vanishing band DC limit
  $b_\rho(\Omega) \to 0$, and Lebesgue-almost-everywhere zero boundary value
  $A_\rho(\omega, \eta) \to 0$.
* **Joint and sequential cooling limit ([`M_cooling`](Challenge.lean#L598), [`M_amplitude`](Challenge.lean#L635), [`M_counterexample`](Challenge.lean#L659)):**
  there is a single cold half-measure $\nu_{\mathrm{cold}}$—common to all
  $\mu \in (1/2, 2/3)$—such that $\nu_{\beta, L} \to \nu_{\mathrm{cold}}$
  weakly as $(\beta, L) \to (\infty, \infty)$ with **no restriction on their
  relative rates**, and every selection $\nu_\beta \to \nu_{\mathrm{cold}}$ as
  $\beta \to \infty$. Restricted to $(-\infty, 1)$, $\nu_{\mathrm{cold}}$ has
  vanishing Drude weight ($D(\nu_{\mathrm{cold}}) = 0$) and a strictly positive
  continuous density $g$ on $(0, 1)$ (`LowDensity ν g`) whose right limit at
  zero is fixed by two canonical Barnes $G$-function products:

$$
\mathcal{A} = G\!\left(\frac{1}{2}\right) G\!\left(\frac{3}{2}\right) > 0,
\qquad
g(0+) = \sigma_0 = \frac{\pi}{2}\thinspace \mathcal{A}^4 > 0.
$$

* **Non-commuting limits and failure of positive-temperature pointwise DC:**
  for every $\mu \in (1/2, 2/3)$ and every selection $\beta \mapsto \nu_\beta$
  of fixed-temperature bulk accumulation points:

| Limit order | Formal predicate | Result |
| --- | --- | --- |
| Cool first ($\beta \to \infty$), then shrink frequency band ($\Omega \downarrow 0$) | `CoolingFirst u v`, `BandDC ν σ` | $\sigma_0 = \frac{\pi}{2}[G(1/2) G(3/2)]^4 > 0$ |
| Cool first ($\beta \to \infty$), then $\eta \downarrow 0$ at each $\omega \in (0, 1)$, then $\omega \downarrow 0$ | `Boundary ν ω (g ω)`, `PointDC ν σ` | $g(\omega)$ on $(0, 1)$, right limit $\sigma_0 > 0$ |
| Shrink frequency band ($\Omega \downarrow 0$) at each fixed $\beta > 0$, then cool ($\beta \to \infty$) | `BandFirst u v` | $0$ |
| Take $\eta \downarrow 0$ then $\omega \downarrow 0$ at fixed $\beta > 0$, then cool | `PointDC ρ v`, `PointIII μ v`, `FullIII μ v` | Fails at **every** $\beta > 0$ and **every** bulk limit $\rho$ (no finite real value $v$) |

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module guide](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Verified theorems

[comparator.json](comparator.json) specifies 15 comparison targets in the
`Thermal` namespace checked by Lake Comparator. [Challenge.lean](Challenge.lean)
(678 physical lines, 30,943 bytes) imports only `Mathlib`, shares its public
definition preamble verbatim with
[Thermal/Statement.lean](Thermal/Statement.lean), and states all 15 targets via
15 `private axiom spec_*` slots passed directly to matching public theorems.
[Solution.lean](Solution.lean) proves all 15 targets across 151 project modules
without importing `Challenge.lean`, contains zero `sorry` placeholders, and
depends solely on Lean's three standard axioms (`propext`, `Classical.choice`,
and `Quot.sound`).

### Open-box static-island theorems (6 targets)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`Thermal.bright`](Challenge.lean#L450) | For $\beta > 0$ and $a < b$, the Lehmann transition weight `strength β a b j` is strictly positive if and only if the current matrix element $j \ne 0$. | [Solution](Solution.lean#L14) |
| [`Thermal.thermal_patch`](Challenge.lean#L463) | Full Gibbs-trace lower bound comparing the weighted partition sum over all label arrays against the subset fixing a finite patch $w$ on $e : T \hookrightarrow S$, with explicit factor `cost A T r β` and arbitrary nonnegative exterior weight $g$. | [Solution](Solution.lean#L24) |
| [`Thermal.packed_line`](Challenge.lean#L484) | Area-normalized intensity lower bound for an absorption line of an isolated probe family $B$ packed across arbitrary disjoint embeddings $e_i$ controlled by patch embeddings $(p_i, w)$ inside a finite `LocalBox`. | [Solution](Solution.lean#L34) |
| [`Thermal.contact_rule`](Challenge.lean#L503) | Identifies the uniform Peierls current $J(\mathbf{1}) = \mathrm{i}[K, X]$ and proves the finite-volume $f$-sum rule equating the total optical weight to $\frac{\pi}{2} \sum_j e^{-\beta E_j} \mathrm{Re}[X, [K, X]]_{jj}$. | [Solution](Solution.lean#L47) |
| [`Thermal.optical_bulk`](Challenge.lean#L515) | Proves existence of at least one weak bulk accumulation point of the area-normalized open-square optical measures `boxes M β` at every $\beta > 0$, prior to imposing isolation. | [Solution](Solution.lean#L55) |
| [`Thermal.theorem_islands`](Challenge.lean#L526) | Main open-box no-go theorem: under `Islands M` at any $\beta > 0$, bulk accumulation points exist, and every accumulation point retains every active finite-box line as a positive atom, satisfies $\mathrm{supp}(\mu) \cap (0, \infty) = \overline{S_\beta} \cap (0, \infty)$, obeys `Gap μ ∨ Accumulating μ`, and excludes `PointDC μ v` for every $v > 0$. | [Solution](Solution.lean#L61) |

### Periodic dimer counterexample theorems (9 targets)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`Thermal.M_edges`](Challenge.lean#L542) | Proves bijection between `(Bool × Spin)` and all 32 physical edge states `Edge`, exact formulas for edge charge, order parameter $X_1$, and right-endpoint occupation $n_R = (1 + \prod_c x_c)/2$, and exact action of logical spin flips on good edges. | [Solution](Solution.lean#L68) |
| [`Thermal.M_twist`](Challenge.lean#L561) | Proves phase invariance of `staticFree μ β θ` and identically zero static stiffness (`stiffness μ β θ = 0`) for every field $\theta$, Hermiticity and partition-function invariance of `twist μ a ξ` in every cut sector $a$, and exact first and second Peierls derivatives (`twistSlope` at $0$ and its `HasDerivAt`). | [Solution](Solution.lean#L80) |
| [`Thermal.M_volume`](Challenge.lean#L575) | Reduces the area-normalized full two-dimensional torus optical measure `opticalM μ β n` ($L = n + 3$) to a single row divided by $L$, eliminating perpendicular rows and diagonal vertices exactly. | [Solution](Solution.lean#L91) |
| [`Thermal.M_thermal`](Challenge.lean#L586) | For every $\mu \in (1/2, 2/3)$, proves existence of thermal selections and a common countable set $C \subset (0, \infty)$ such that every bulk accumulation point at every $\beta > 0$ satisfies `Hot C ν` (concentration on $C$, positive atoms and divergent boundary values on $C$, $D = 0$, finite inverse-square moment, $o_\beta(\Omega^2)$ low-band mass, `BandDC ν 0`, and Lebesgue-a.e. zero boundary value). | [Solution](Solution.lean#L97) |
| [`Thermal.M_cooling`](Challenge.lean#L598) | For every $\mu \in (1/2, 2/3)$, proves existence of a unique joint weak limit $\nu$ as $(\beta, n) \to (\infty, \infty)$ along `ℝ × ℕ` with arbitrary relative rates, to which every `ThermalSelection μ u` converges as $\beta \to \infty$. | [Solution](Solution.lean#L105) |
| [`Thermal.M_polarization`](Challenge.lean#L609) | Proves the unprojected finite-torus positive-frequency polarization formula `mass (opticalM μ β n) s = polarizationSum β (torusM μ (n + 3)) s / (n + 3)^2`. | [Solution](Solution.lean#L113) |
| [`Thermal.M_fragment`](Challenge.lean#L622) | For any length $L$, cut configuration $a$, diagonal potential $V$, and $\beta > 0$, proves the exact contact identity $[P, [H, P]] = F$ (`quantum a`), inverse-square moment bound $\le \pi \beta L^2$, and total optical mass bound $\le 2 \pi L$. | [Solution](Solution.lean#L119) |
| [`Thermal.M_amplitude`](Challenge.lean#L635) | Proves absolute convergence of the canonical Barnes logarithm series `barnesTerm z` at $\lvert z \rvert = 1/2$ and convergence of the rescaled flat Cauchy product `flatAmplitude L` to $G(1/2) G(3/2)$. | [Solution](Solution.lean#L128) |
| [`Thermal.M_counterexample`](Challenge.lean#L659) | Full synthesis theorem: exhibits a single $\mu$-independent $(\mathcal{A}, \nu, g)$ with $`L^{1/4} D_L^{\mathrm{C}} \to \mathcal{A}`$ (`flatAmplitude`), $\sigma_0 = \frac{\pi}{2}\mathcal{A}^4 > 0$, `LowDensity ν g` ($`\nu\vert_{(-\infty,1)} = g(\omega)\mathbf{1}_{(0,1)}(\omega)\thinspace d\omega`$), $g(0) = \sigma_0$, $D(\nu) = 0$, `Boundary ν x (g x)` on $(0, 1)$, `BandDC ν σ_0`, and `PointDC ν σ_0`, and proves for every $\mu \in (1/2, 2/3)$ joint and selection cooling to $\nu$, density of the common thermal pole set $C_\mu$ in $(0, 1)$, failure of `PointDC ρ v` for every $\beta > 0$, every fixed-temperature bulk accumulation point $\rho$, and every $v \in \mathbb{R}$, refutation of `PointIII` and `FullIII`, `BandFirst u v ↔ v = 0`, and `CoolingFirst u v ↔ v = σ_0`. | [Solution](Solution.lean#L134) |

## Reading the specification

The public specification preamble in [Challenge.lean](Challenge.lean) is
duplicated verbatim in [Thermal/Statement.lean](Thermal/Statement.lean) (checked
by both [scripts/audit.py](scripts/audit.py) and
[scripts/check.py](scripts/check.py)).

| Component | Meaning |
| --- | --- |
| [Lehmann weights and frame changes](Challenge.lean#L12) | `Op`, `energy`, `strength`, `coeff`, `Z`, `raw`, `response`, `point`, `plusE`, `plusJ`, `Change`. |
| [Peierls families and finite local boxes](Challenge.lean#L54) | `Probe`, `off`, `Splits`, `Probe.opt`, `comm`, `Words`, `LocalBox`, `cost`, `LocalBox.part`, `LocalBox.total`, `LocalBox.avg`. |
| [Optical half-measures and boundary predicates](Challenge.lean#L136) | `Spectrum`, `mass`, `atEnergy`, `spike`, `lines`, `LocalBox.spectrum`, `Bulk`, `Drude`, `band`, `poisson`, `absorb`, `Boundary`, `PointDC`, `Gap`, `Accumulating`. |
| [Planar open rectangles and island isolation](Challenge.lean#L180) | `Rect`, `Cells`, `Translate`, `Plane`, `Islands`, `active`, `boxes`, `IslandResult`. |
| [Physical tables and tensor copies](Challenge.lean#L215) | `Table`, `modes`, `table`, `Table.current`, `Table.opt`, `Table.light`, `Table.sum`, `Table.mix`, `Table.dark`, `Table.rebase`, `Many`, `Table.copies`. |
| [Periodic dimer torus Hamiltonian and twists](Challenge.lean#L278) | `Color`, `Spin`, `Edge`, `Row`, `Cuts`, `Vertex`, `Square`, `physical`, `charge`, `rightN`, `orderX`, `pairX`, `drive`, `localV`, `potential`, `quantum`, `ringH`, `ringP`, `twist`, `rowM`, `vertices`, `torusM`, `opticalM`, `InWindow`, `Fields`, `staticFree`, `stiffness`, `twistSlope`. |
| [Thermal selections, density, Barnes product, and limit orders](Challenge.lean#L366) | `ThermalSelection`, `BandDC`, `Hot`, `DenseLines`, `PointIII`, `FullIII`, `flatLog`, `flatAmplitude`, `barnesTerm`, `barnesAtOnePlus`, `LowDensity`, `BandFirst`, `CoolingFirst`, `polarizationSum`. |

An independent deterministic exact combinatorial check in
[`scripts/finite.py`](scripts/finite.py) (standard library only, zero floating
point, zero randomness, lying outside `comparator.json`) enumerates all 32
physical 5-bit edge states, all 64 good-edge logical flips with their integer
Peierls exponents, and all bad–good bond energies $\lbrace -3, -1, 1, 3 \rbrace$.

## How the proof works

The 150 modules in [`Thermal/`](Thermal/) are organized into seven stages
(detailed in [docs/Proof.md](docs/Proof.md) and indexed in
[docs/Modules.md](docs/Modules.md)):

1. **Open-box static islands (17 modules, closure of `Thermal.Islands`).**
   Unitary Hilbert–Schmidt invariance handles degenerate energy blocks, scalar
   convexity of $e^{-\beta E}$ gives the full-Gibbs patch insertion bound
   (`thermal_patch`), iterated probe zeroing on tiled translates yields the
   uniform line lower bound (`packed_line`), and double-commutator bounds
   ($\pi r^4 / 2$ total mass and $4 \pi r^8$ second moment) give tightness,
   support equality, and the gap-or-poles dichotomy (`theorem_islands`).
2. **Periodic dimer torus and positive-temperature spectrum (30 modules).**
   Diagonal unitary conjugation establishes $\Upsilon = 0$ (`M_twist`) and exact
   one-row reduction (`M_volume`). An inert-spin exchange exposes frozen bad-edge
   spins as a 32-letter static alphabet with conditional probability lower bound
   $p_m = 32^{-m} e^{-68 \beta m}$ and good-run upper decay $q^\ell$
   ($q = 1 - p_1 < 1$). Splitting a cut row into maximal good runs with fixed
   endpoint spins yields uniform fragment bounds ($\pi \beta \ell^2$ inverse-square
   moment and $2 \pi \ell$ total mass, [`M_fragment`](Challenge.lean#L622)),
   summable geometric domination by a common finite measure $\Lambda$,
   temperature-independent positive atoms $C_\mu$, and a dyadic Poisson iteration
   giving Lebesgue-a.e. zero boundary values (`M_thermal`).
3. **Cooling limit and product-vacuum moment convergence (39 modules).**
   Each bad edge increases energy by at least $3$, giving defect-density bound
   $\mathbb{E}\lvert a \rvert / L \le \log(32)/(3\beta)$. Mapping each good
   chain to Majorana operators with NS/R boundary conditions bounds the
   fermionic excitation density on any joint limit $(\beta, L) \to (\infty, \infty)$
   without assuming Wick's theorem at positive temperature. Factorial bounds
   $`\lVert [O, \mathrm{ad}_H^{2k+1} O_i] \rVert \le 160^{2k+2}(2k+2)!`$ yield
   exponential integrability of $\cosh(t \omega)$ for $\lvert t \rvert \le 1/640$,
   analytic continuation of the moment-generating function, and unique weak
   convergence (`M_cooling`) matching the product NS vacuum of four critical
   Majorana chains.
4. **Reference four-chain spectrum and coherent spin transitions (6 modules).**
   Choosing the seam sign to match the NS vacuum parity places every excited
   state reachable from the NS vacuum by $X_j$ in the R sector with exact positive
   gap $\delta_L = 2 \tan(\pi/(4L))$
   and transition energies $\delta_L + \sum_{k \in T} 4 \sin(\pi k/L)$. Real
   orthogonal translation operators enforce momentum conservation
   $\prod_c \prod_{k \in T_c} e^{2\pi \mathrm{i} k / L} = 1$ across the four
   chains, with vacuum translation signs canceling fourfold.
5. **Finite Cauchy determinant, Wallis ratios, smooth corrections, and Barnes products (21 modules).**
   Exterior-algebra Laplace expansion proves $\lVert B_T(0) \rVert_{\mathrm{HS}}^2 = \lvert \det D \rvert$
   without assuming invertibility, reducing the two zero-mode parity amplitudes
   to a single signed Cauchy determinant times $\sqrt{2}$. Separating the flat
   Cauchy product $D_L^{\mathrm{C}}$ from smooth midpoint-difference
   corrections yields $L p_L^4 \to 2\pi \mathcal{A}^4$ with
   $\mathcal{A} = G(1/2) G(3/2)$ (`M_amplitude`) and uniform $O(n / L^2)$ error
   bounds across arbitrary excitation counts.
6. **Four-color weighted strict-partition law (14 modules).**
   An explicit partial-fraction residue identity gives exact up/down transition
   rates with total level weight $\sum_{\lvert p \rvert = n} W(p) = b_n$
   ($n b_n^2 \to 1/\pi$). Inserting the largest part last yields a one-sided
   drift inequality making $\mathbb{E}_n F / (n + 1 - d)^d$ monotone
   nonincreasing for $n \ge d$ and hence convergent for every product $F$ of
   colored power sums of total degree $d$,
   establishing convergence of all normalized moments and hence weak convergence
   of empirical part-size measures on $\lbrace 1, 2, 3, 4 \rbrace \times [0, 1]$
   (retaining mass at size $0$) by Stone–Weierstrass.
7. **Low-frequency density, real-axis boundary values, and limit-order assembly (23 modules).**
   Along $L = 8M$, momentum conservation below energy $1$ equates the left- and
   right-endpoint partition levels $\lvert p \rvert = \lvert q \rvert = n \le M$.
   Representing the sum as a step integral on $(0, 1/8]$, passing to the weak
   limit of independent shape pairs with continuous coupling factor $\exp(\Psi)$,
   and inverting the strictly increasing energy map ($\partial_s e \ge 4\pi$)
   gives the continuous positive density $g$ on $[0, 1]$ with $g(0) = \sigma_0$.
   Direct Cauchy-kernel scaling establishes `Boundary ν ω (g ω)` for every
   $\omega \in (0, 1)$, weak open-set lower semicontinuity forces density of
   $C_\mu$ in $(0, 1)$, and continuity of $\nu_{\mathrm{cold}}$ at endpoints
   yields `BandFirst u v ↔ v = 0` versus `CoolingFirst u v ↔ v = σ_0`
   (`M_counterexample`).

## Scope and limitations

* **Open-box isolation hypothesis:** `Thermal.theorem_islands` assumes
  translated single-copy factorization across the full Peierls family
  (`Islands`) for static finite-valued labels; it does not cover dynamical
  switches, exterior-modulated internal spectra, or periodic boundary
  conditions without a separate splitting proof. It leaves open the limiting
  Drude mass at zero and permits a continuous component on the closure of the
  finite-box lines.
* **Parameter window and model scope:** the periodic counterexample theorems
  apply to `torusM μ L` at spin coupling $J = 1$, zero extra hopping, and
  $1/2 < \mu < 2/3$. We make no claim about uniqueness of the fixed-temperature
  thermodynamic limit as $L \to \infty$, density of bright lines for a single
  fixed boundary-spin configuration, additional hopping terms, or generic
  metallic transport phases.

## Verification

Offline source, metadata, non-comment Lean digest, and manifest integrity can
be checked without invoking Lean:

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/finite.py
```

Full single-pass verification (`VERIFY_JOBS=2 bash scripts/verify.sh`, building
all 152 buildable modules cleanly with zero warnings, checking 158 axiom
declarations, and running dual-kernel Lake Comparator replay with both
`con-ron --jobs=2 --verified` accepting `71,151` exported declarations and
Lean's default kernel accepting the solution) completed on a dedicated `x86_64`
Linux host in `596 s` (`601 s` including dependency restore), alongside an
independent isolated replay of the six open-box theorems alone
(`scripts/verify-islands.sh`, `196 s`, `44,942` declarations accepted by
`con-ron`). See [docs/Verification.md](docs/Verification.md) for measured
timings, peak RSS, SHA-256 manifests, and `PalomarSubmission` static-check
records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex developed the formal
proofs, exact finite checks, and verification scripts. The local verification
harness adapts script patterns from the companion Apache-2.0 repositories
[`takkyu2/bm-cylinder-z-lean`](https://github.com/takkyu2/bm-cylinder-z-lean)
and [`takkyu2/holsm-counting-lean`](https://github.com/takkyu2/holsm-counting-lean)
(Zenodo Concept DOI [10.5281/zenodo.25667914](https://doi.org/10.5281/zenodo.25667914)),
with zero shared Lean code or Lake dependencies. Citation metadata is provided
in [CITATION.cff](CITATION.cff), Palomar v0.4 metadata in
[formalization.yaml](formalization.yaml), and a manual preflight workflow in
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
(requiring the repository to be public).
