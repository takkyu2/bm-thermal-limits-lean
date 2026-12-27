# Module Architecture

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This document indexes all 153 Lean source files (`15,654` physical lines) in
the repository: the three root files ([`Challenge.lean`](../Challenge.lean),
[`Solution.lean`](../Solution.lean), [`Axioms.lean`](../Axioms.lean)) and the
150 self-contained proof modules in [`Thermal/`](../Thermal/). Every `.lean`
file starts with `module`, uses only pinned `Mathlib` v4.36.0, and stays well
below Palomar's `10,000`-line limit (maximum `678` lines). No file in
`Solution`'s 151-module import closure imports `Challenge.lean`.

## 1. Root files (3 files, 1,009 lines)

* [`Challenge.lean`](../Challenge.lean) (`678` lines, `30,943` bytes):
  standalone specification importing only `Mathlib`, defining all shared model
  and observable symbols and declaring all 15 comparison targets via 15
  `private axiom spec_*` slots.
* [`Solution.lean`](../Solution.lean) (`153` lines, `8,255` bytes): independent
  proof entry point importing `Thermal.Counterexample` (never importing
  `Challenge.lean`) and proving all 15 public targets in `Thermal`.
* [`Axioms.lean`](../Axioms.lean) (`178` lines): `#check` audit of all 15
  comparison targets and `#print axioms` audit of 158 declarations (all 15
  public targets plus 143 key internal lemmas).

## 2. Proof modules in `Thermal/` (150 files, 14,645 lines)

### 2.1 Open-box static-island no-go theorem (17 modules, 1,887 lines)

This self-contained closure of `Thermal.Islands` can also be replayed
independently via [`scripts/verify-islands.sh`](../scripts/verify-islands.sh).

* [`Thermal/Statement.lean`](../Thermal/Statement.lean) (`441` lines): public
  definition preamble matching `Challenge.lean` verbatim.
* [`Thermal/Grid.lean`](../Thermal/Grid.lean) (`65` lines): disjoint square
  tiling (`packedAt`, `packed_translate`, `packed_disjoint`, `packed_area`).
* [`Thermal/Spectral.lean`](../Thermal/Spectral.lean) (`109` lines): partition
  function positivity, Lehmann nonnegativity, and unitary frame invariance
  (`Change.raw_eq`).
* [`Thermal/Words.lean`](../Thermal/Words.lean) (`70` lines): Peierls phase
  differentiation (`Words.velocity`, `Words.contact`, `Words.second`).
* [`Thermal/Gibbs.lean`](../Thermal/Gibbs.lean) (`83` lines): scalar-convexity
  partition comparison (`gibbs_compare`).
* [`Thermal/Product.lean`](../Thermal/Product.lean) (`74` lines): exact tensor
  additivity of finite optical response (`tensor_response`).
* [`Thermal/Moment.lean`](../Thermal/Moment.lean) (`110` lines): finite contact
  and second-moment double-commutator identities (`raw_contact`, `raw_second`).
* [`Thermal/Patch.lean`](../Thermal/Patch.lean) (`123` lines): local label-flip
  norm estimates (`2 |T| r^2`) and Gibbs patch comparison.
* [`Thermal/Split.lean`](../Thermal/Split.lean) (`87` lines): single-copy
  Peierls factorization removal (`Splits.remove`).
* [`Thermal/Bounds.lean`](../Thermal/Bounds.lean) (`102` lines): uniform contact
  ($r^4 V$) and nested double-commutator ($8 r^8 V$) operator-norm bounds.
* [`Thermal/Insert.lean`](../Thermal/Insert.lean) (`38` lines): full-Gibbs
  patch insertion (`insertion`, proving `Thermal.thermal_patch`).
* [`Thermal/Copies.lean`](../Thermal/Copies.lean) (`84` lines): iterated copy
  extraction (`packed`, proving `Thermal.packed_line`).
* [`Thermal/SumRule.lean`](../Thermal/SumRule.lean) (`62` lines): uniform
  total-mass ($\pi r^4 / 2$) and second-moment ($4 \pi r^8$) bounds.
* [`Thermal/Mass.lean`](../Thermal/Mass.lean) (`104` lines): finite-measure
  arithmetic, tail bounds, and `LocalBox.spectrum` evaluation.
* [`Thermal/Poisson.lean`](../Thermal/Poisson.lean) (`126` lines): Lorentzian
  absorption continuity (`weak_absorb`), atom poles (`atom_pole`), gap
  vanishing (`inside_gap`), and exclusion of positive pointwise DC (`no_dc`).
* [`Thermal/Tight.lean`](../Thermal/Tight.lean) (`72` lines): Prokhorov weak
  compactness (`tight_bulk`) and Portmanteau closed/open inequalities.
* [`Thermal/Islands.lean`](../Thermal/Islands.lean) (`137` lines): bulk
  existence (`bulk_exists`), positive-atom retention (`line_atom`), support
  equality (`supported`), gap-or-poles dichotomy (`dichotomy`), and
  `conclusion` (proving `Thermal.optical_bulk` and `Thermal.theorem_islands`).

### 2.2 Periodic dimer torus and positive-temperature spectrum (30 modules, 2,679 lines)

* **Microscopic encoding, gauge invariance, and row reduction:**
  [`Thermal/Basic.lean`](../Thermal/Basic.lean) (`89` lines, Hermiticity and
  diagonal bounds),
  [`Thermal/Edge.lean`](../Thermal/Edge.lean) (`83` lines, `edgeEquiv` and
  32-state edge identities proving `Thermal.M_edges`),
  [`Thermal/Frame.lean`](../Thermal/Frame.lean) (`86` lines, spectral-frame
  intertwining `Frame.same`),
  [`Thermal/Law.lean`](../Thermal/Law.lean) (`67` lines, finite probability
  expectations),
  [`Thermal/Trace.lean`](../Thermal/Trace.lean) (`82` lines, `Table.mix_opt`,
  `Table.sum_opt`, `Table.dark_opt`),
  [`Thermal/FiniteOpt.lean`](../Thermal/FiniteOpt.lean) (`79` lines,
  `Table.integral`, `Table.light_mass`),
  [`Thermal/Rearrange.lean`](../Thermal/Rearrange.lean) (`114` lines,
  coordinate rebasing `table_move`),
  [`Thermal/Inverse.lean`](../Thermal/Inverse.lean) (`91` lines,
  `Table.inv_moment` and `finite_envelope`),
  [`Thermal/Phase.lean`](../Thermal/Phase.lean) (`151` lines, diagonal gauge
  conjugation `twist_eq`, `phaseStatic`, `phaseResponse`, and `per_row`,
  proving `Thermal.M_twist` and `Thermal.M_volume`).
* **Frozen-spin alphabet and periodic row cutting:**
  [`Thermal/Hold.lean`](../Thermal/Hold.lean) (`95` lines, inert-spin exchange
  `exch_H` and `held_mix`),
  [`Thermal/Mixture.lean`](../Thermal/Mixture.lean) (`72` lines, exact $16^L$
  cancellation `optical_avg`),
  [`Thermal/RowBounds.lean`](../Thermal/RowBounds.lean) (`122` lines, $68 m$
  letter-change bound `held_diff`),
  [`Thermal/Force.lean`](../Thermal/Force.lean) (`127` lines, $p_m$ insertion
  `patch_prob` and good-run upper bound `no_defect`),
  [`Thermal/Cyclic.lean`](../Thermal/Cyclic.lean) (`133` lines, cyclic arc
  indexing and `Run.unique`),
  [`Thermal/Glue.lean`](../Thermal/Glue.lean) (`95` lines, maximal-run
  decomposition `has_run`),
  [`Thermal/Fragment.lean`](../Thermal/Fragment.lean) (`85` lines, fixed-end
  fragment Hamiltonian `segH` and `Run.held_eq`),
  [`Thermal/Boundary.lean`](../Thermal/Boundary.lean) (`85` lines, exterior
  separation),
  [`Thermal/Readout.lean`](../Thermal/Readout.lean) (`89` lines, partial
  polarization removal `Run.remove`),
  [`Thermal/Pieces.lean`](../Thermal/Pieces.lean) (`69` lines, additive
  fragment expansion `split_opt`).
* **Fragment domination, polarization formula, common atoms, and a.e. boundary:**
  [`Thermal/Stage.lean`](../Thermal/Stage.lean) (`121` lines, `fragment_bound`,
  common dominating measure `capM`, and `cap_inverse`),
  [`Thermal/SegmentBound.lean`](../Thermal/SegmentBound.lean) (`75` lines,
  exact contact `row_contact` and `segment_estimate`, proving `Thermal.M_fragment`),
  [`Thermal/Polarization.lean`](../Thermal/Polarization.lean) (`37` lines,
  `polarization_identity`, proving `Thermal.M_polarization`),
  [`Thermal/HotUpper.lean`](../Thermal/HotUpper.lean) (`85` lines,
  `volume_upper` with remainder $r_L$),
  [`Thermal/HotTight.lean`](../Thermal/HotTight.lean) (`114` lines,
  `exists_hot` and `dominated_hot`),
  [`Thermal/Pattern.lean`](../Thermal/Pattern.lean) (`73` lines, fixed-pattern
  atom lower bound `fragment_lower`),
  [`Thermal/Lights.lean`](../Thermal/Lights.lean) (`91` lines, common countable
  set `lights μ` and `thermal_support`),
  [`Thermal/Little.lean`](../Thermal/Little.lean) (`60` lines, `inverse_little`,
  `inverse_band`, and `thermal_drude`),
  [`Thermal/Dyadic.lean`](../Thermal/Dyadic.lean) (`83` lines, dyadic Poisson
  iteration `dyadic_bound`),
  [`Thermal/AlmostEvery.lean`](../Thermal/AlmostEvery.lean) (`79` lines,
  Lebesgue differentiation `singular_boundary` and `thermal_ae`),
  [`Thermal/Thermal.lean`](../Thermal/Thermal.lean) (`47` lines, `hot_result`,
  `selections`, `hot_no_point`, `no_III`, proving `Thermal.M_thermal`).

### 2.3 Cooling limit and product-vacuum moment convergence (39 modules, 4,071 lines)

* **Variational defect bound:**
  [`Thermal/Ensemble.lean`](../Thermal/Ensemble.lean) (`117` lines),
  [`Thermal/Ket.lean`](../Thermal/Ket.lean) (`81` lines),
  [`Thermal/Entropy.lean`](../Thermal/Entropy.lean) (`77` lines, `row_entropy`),
  [`Thermal/Defect.lean`](../Thermal/Defect.lean) (`92` lines, `defect_cost`,
  `near_full`, `defect_small`).
* **Majorana chains, NS/R diagonalization, and CAR product vacuum:**
  [`Thermal/Wire.lean`](../Thermal/Wire.lean) (`129` lines),
  [`Thermal/Major.lean`](../Thermal/Major.lean) (`110` lines, `Wire.χCAR`),
  [`Thermal/Wave.lean`](../Thermal/Wave.lean) (`122` lines),
  [`Thermal/Mode.lean`](../Thermal/Mode.lean) (`124` lines, `ann_car`),
  [`Thermal/Ram.lean`](../Thermal/Ram.lean) (`110` lines, `rAnn_car`),
  [`Thermal/Inversion.lean`](../Thermal/Inversion.lean) (`115` lines, `inversion`),
  [`Thermal/Quad.lean`](../Thermal/Quad.lean) (`139` lines, `quad_NS`, `quad_R`),
  [`Thermal/Seam.lean`](../Thermal/Seam.lean) (`117` lines, `quad_seam`, `spin_close`),
  [`Thermal/Car.lean`](../Thermal/Car.lean) (`94` lines),
  [`Thermal/Vac.lean`](../Thermal/Vac.lean) (`88` lines),
  [`Thermal/Line.lean`](../Thermal/Line.lean) (`89` lines, `CAR.line`, `Line.sandwich`),
  [`Thermal/Fock.lean`](../Thermal/Fock.lean) (`75` lines, `CAR.resolve`),
  [`Thermal/Tensor.lean`](../Thermal/Tensor.lean) (`99` lines),
  [`Thermal/Strand.lean`](../Thermal/Strand.lean) (`116` lines, `ringH_clear`, `ground_kill`).
* **Low-excitation density, local Wick contractions, and nested commutators:**
  [`Thermal/Occupy.lean`](../Thermal/Occupy.lean) (`120` lines, `thermal_cost`),
  [`Thermal/Low.lean`](../Thermal/Low.lean) (`88` lines, `thermal_count`),
  [`Thermal/Front.lean`](../Thermal/Front.lean) (`79` lines, `Wire.parseval`),
  [`Thermal/Contract.lean`](../Thermal/Contract.lean) (`79` lines, `contraction_limit`),
  [`Thermal/Scene.lean`](../Thermal/Scene.lean) (`127` lines),
  [`Thermal/Wick.lean`](../Thermal/Wick.lean) (`108` lines),
  [`Thermal/Normal.lean`](../Thermal/Normal.lean) (`119` lines, `Scene.normal`),
  [`Thermal/Gate.lean`](../Thermal/Gate.lean) (`110` lines),
  [`Thermal/Reach.lean`](../Thermal/Reach.lean) (`134` lines),
  [`Thermal/Nest.lean`](../Thermal/Nest.lean) (`115` lines, `local_bound_n`),
  [`Thermal/LocalOp.lean`](../Thermal/LocalOp.lean) (`113` lines),
  [`Thermal/OptLocal.lean`](../Thermal/OptLocal.lean) (`139` lines, `Scene.local_cold`),
  [`Thermal/Pave.lean`](../Thermal/Pave.lean) (`71` lines),
  [`Thermal/ColdAvg.lean`](../Thermal/ColdAvg.lean) (`111` lines, `vanish_bill`,
  `thermal_sample`, `reference_sample`),
  [`Thermal/NestGap.lean`](../Thermal/NestGap.lean) (`102` lines, `raw_nest`),
  [`Thermal/GibbsMoment.lean`](../Thermal/GibbsMoment.lean) (`76` lines, `thermal_mom`).
* **Moment-determined weak convergence:**
  [`Thermal/Cap.lean`](../Thermal/Cap.lean) (`96` lines),
  [`Thermal/Clip.lean`](../Thermal/Clip.lean) (`92` lines, `cap_lim`),
  [`Thermal/Cosh.lean`](../Thermal/Cosh.lean) (`99` lines, strip radius $1/640$),
  [`Thermal/Mirror.lean`](../Thermal/Mirror.lean) (`111` lines, `Capped.unique`),
  [`Thermal/Cooling.lean`](../Thermal/Cooling.lean) (`88` lines, `slab_cools`,
  `selection_cools`, proving `Thermal.M_cooling`).

### 2.4 Reference four-chain spectrum and coherent spin transitions (6 modules, 523 lines)

* [`Thermal/Parity.lean`](../Thermal/Parity.lean) (`121` lines): NS vacuum
  parity and parity-matched reference seam.
* [`Thermal/StateEnergy.lean`](../Thermal/StateEnergy.lean) (`69` lines):
  single-chain NS/R eigenenergies.
* [`Thermal/ManyEnergy.lean`](../Thermal/ManyEnergy.lean) (`102` lines):
  four-chain excitation projections and orthogonality.
* [`Thermal/RefMoment.lean`](../Thermal/RefMoment.lean) (`82` lines): exact
  agreement of reference moments with the cooled moment limits.
* [`Thermal/VacGap.lean`](../Thermal/VacGap.lean) (`87` lines): exact vacuum
  energy gap $\delta_L = 2\tan(\pi/(4L)) > 0$.
* [`Thermal/VacLight.lean`](../Thermal/VacLight.lean) (`62` lines): discrete
  reference optical sequence `vacLight` and weak-limit equality
  `spectral_cooling`.

### 2.5 Finite Cauchy determinant, Wallis ratios, smooth corrections, and Barnes products (21 modules, 2,344 lines)

* **Coherent translations and exterior-algebra determinant:**
  [`Thermal/RealVac.lean`](../Thermal/RealVac.lean) (`93` lines, transposition
  symmetry of vacuum projections),
  [`Thermal/Move.lean`](../Thermal/Move.lean) (`137` lines, real orthogonal
  spin shifts $T_R, T_N$),
  [`Thermal/MoveChi.lean`](../Thermal/MoveChi.lean) (`129` lines, mode phases),
  [`Thermal/Raising.lean`](../Thermal/Raising.lean) (`159` lines, momentum
  selection rule `selection_rule` and `rate_eq`),
  [`Thermal/Wedge.lean`](../Thermal/Wedge.lean) (`142` lines, exterior-algebra
  Laplace expansion `contracted_det`),
  [`Thermal/Overlap.lean`](../Thermal/Overlap.lean) (`57` lines, `overlap_det`),
  [`Thermal/Blades.lean`](../Thermal/Blades.lean) (`187` lines, Majorana
  conjugator $K$ and opposite-parity zero-mode cancellation),
  [`Thermal/Entries.lean`](../Thermal/Entries.lean) (`129` lines, Cauchy matrix
  entries and `prob_det`).
* **Chord factorization, Wallis bounds, Barnes product, and smooth errors:**
  [`Thermal/CauchyDet.lean`](../Thermal/CauchyDet.lean) (`100` lines, `cauchy_sq`),
  [`Thermal/Chord.lean`](../Thermal/Chord.lean) (`81` lines, `chord_log`),
  [`Thermal/LogDet.lean`](../Thermal/LogDet.lean) (`101` lines, `prob_pos`, `log_base`),
  [`Thermal/Ratio.lean`](../Thermal/Ratio.lean) (`93` lines, `row_ratio`),
  [`Thermal/Single.lean`](../Thermal/Single.lean) (`94` lines, `log_single`),
  [`Thermal/Wallis.lean`](../Thermal/Wallis.lean) (`149` lines, `half_limit`,
  Wallis bounds $\frac{1}{4(n+1)} \le r_n \le \frac{1}{4n}$),
  [`Thermal/Flat.lean`](../Thermal/Flat.lean) (`65` lines, `flat_limit`),
  [`Thermal/Barnes.lean`](../Thermal/Barnes.lean) (`100` lines, `barnes_sum`,
  `barnes_partial`, `barnes_value`, proving `Thermal.M_amplitude`),
  [`Thermal/Smooth.lean`](../Thermal/Smooth.lean) (`141` lines, smooth
  second-difference integral identities for $\log\mathrm{sinc}$ and $\log\cos$),
  [`Thermal/ShiftGrid.lean`](../Thermal/ShiftGrid.lean) (`129` lines, `grid_limit`),
  [`Thermal/Curve.lean`](../Thermal/Curve.lean) (`106` lines, `base_limit`:
  $L p_L^4 \to 2\pi \mathcal{A}^4$),
  [`Thermal/Factor.lean`](../Thermal/Factor.lean) (`72` lines),
  [`Thermal/FactorBound.lean`](../Thermal/FactorBound.lean) (`80` lines,
  `single_bound`: $O(n/L^2)$ uniform single-part error).

### 2.6 Four-color weighted strict-partition law (14 modules, 1,247 lines)

* [`Thermal/Residue.lean`](../Thermal/Residue.lean) (`79` lines, `residue_identity`),
* [`Thermal/Flow.lean`](../Thermal/Flow.lean) (`98` lines, `down_sum`, `up_sum`),
* [`Thermal/Bias.lean`](../Thermal/Bias.lean) (`67` lines, `down_bias`),
* [`Thermal/PartWeight.lean`](../Thermal/PartWeight.lean) (`55` lines),
* [`Thermal/PartBalance.lean`](../Thermal/PartBalance.lean) (`91` lines, `branch_flow`),
* [`Thermal/Colored.lean`](../Thermal/Colored.lean) (`88` lines),
* [`Thermal/BoxEdge.lean`](../Thermal/BoxEdge.lean) (`56` lines),
* [`Thermal/FlowSum.lean`](../Thermal/FlowSum.lean) (`128` lines, `flow_sum`, `total_weight`),
* [`Thermal/PartPower.lean`](../Thermal/PartPower.lean) (`131` lines, `mono_drift`),
* [`Thermal/PowerLimit.lean`](../Thermal/PowerLimit.lean) (`90` lines,
  `shifted_antitone`, `mono_limit`),
* [`Thermal/PolySpan.lean`](../Thermal/PolySpan.lean) (`83` lines),
* [`Thermal/Marks.lean`](../Thermal/Marks.lean) (`57` lines),
* [`Thermal/ShapeTests.lean`](../Thermal/ShapeTests.lean) (`93` lines, `law_determine`),
* [`Thermal/ShapeLaw.lean`](../Thermal/ShapeLaw.lean) (`131` lines,
  `partition_weak`, `pair_weak`).

### 2.7 Low-frequency density, boundary values, and limit-order assembly (23 modules, 1,894 lines)

* **Matched-level expansion and continuous shape kernels:**
  [`Thermal/Bare.lean`](../Thermal/Bare.lean) (`97` lines),
  [`Thermal/Ends.lean`](../Thermal/Ends.lean) (`133` lines),
  [`Thermal/Join.lean`](../Thermal/Join.lean) (`95` lines),
  [`Thermal/SoftCut.lean`](../Thermal/SoftCut.lean) (`62` lines),
  [`Thermal/Placement.lean`](../Thermal/Placement.lean) (`99` lines, `paired_integral`, `block_zero`),
  [`Thermal/PartFactor.lean`](../Thermal/PartFactor.lean) (`109` lines, `joined_prob`, `full_error_bound`),
  [`Thermal/Speed.lean`](../Thermal/Speed.lean) (`83` lines),
  [`Thermal/Derivative.lean`](../Thermal/Derivative.lean) (`86` lines, `soft_hasDeriv`, `pair_floor`),
  [`Thermal/PairKernel.lean`](../Thermal/PairKernel.lean) (`104` lines, `psi_fin`),
  [`Thermal/Envelope.lean`](../Thermal/Envelope.lean) (`118` lines),
  [`Thermal/Bracket.lean`](../Thermal/Bracket.lean) (`97` lines, `block_compare`),
  [`Thermal/Stairs.lean`](../Thermal/Stairs.lean) (`92` lines, `stairs_int`),
  [`Thermal/Profile.lean`](../Thermal/Profile.lean) (`73` lines, `stairs_limit`, `profile_test`).
* **Energy-scale inversion, low-frequency measure, real-axis limits, and synthesis:**
  [`Thermal/InverseScale.lean`](../Thermal/InverseScale.lean) (`71` lines, `inverse_cont`),
  [`Thermal/Jacobian.lean`](../Thermal/Jacobian.lean) (`80` lines, `profile_change`, `density_zero_eq`),
  [`Thermal/SwapInt.lean`](../Thermal/SwapInt.lean) (`38` lines, `density_test`),
  [`Thermal/Ramp.lean`](../Thermal/Ramp.lean) (`66` lines, `open_test_ext`),
  [`Thermal/LowRep.lean`](../Thermal/LowRep.lean) (`63` lines, `vacuum_density`, `LowDensity.no_atom`),
  [`Thermal/LineTest.lean`](../Thermal/LineTest.lean) (`71` lines, `cauchy_test`),
  [`Thermal/RealBoundary.lean`](../Thermal/RealBoundary.lean) (`67` lines, `tails_zero`, `LowDensity.real_boundary`, `LowDensity.band`, `LowDensity.point`),
  [`Thermal/WeakBand.lean`](../Thermal/WeakBand.lean) (`71` lines, `weak_Ioc`),
  [`Thermal/Orders.lean`](../Thermal/Orders.lean) (`61` lines, `LowDensity.dense`, `band_first`, `LowDensity.cool_first`),
  [`Thermal/Counterexample.lean`](../Thermal/Counterexample.lean) (`58` lines, `full_counterexample`, proving `Thermal.M_counterexample`).
