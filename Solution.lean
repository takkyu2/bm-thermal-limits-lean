module

public import Thermal.Counterexample

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 20000
namespace Thermal

/-- A current matrix element is bright at every positive temperature. -/
theorem bright (β a b : ℝ) (j : ℂ) (hβ : 0 < β) (h : a < b) :
    0 < strength β a b j ↔ j ≠ 0 := by
  have h₁ : 0 < Real.exp (-β*a) - Real.exp (-β*b) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (by linarith)))
  have h₂ : 0 < b-a := sub_pos.mpr h
  unfold strength
  have hp : 0 < Real.pi * (Real.exp (-β*a) - Real.exp (-β*b)) / (b-a) := by positivity
  rw [mul_pos_iff_of_pos_left hp, sq_pos_iff, norm_ne_zero_iff]

/-- Full Gibbs trace comparison, including arbitrary exterior conditions. -/
theorem thermal_patch {ι S A T : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {r : ℕ} [Fintype S] [Fintype A] [DecidableEq S] [Fintype T] [DecidableEq T]
    [DecidableEq A] (M : LocalBox A S ι r) (β : ℝ) (hβ : 0 < β) (e : T ↪ S) (w : T → A)
    (g : (S → A) → ℝ) (hg : ∀ τ, 0 ≤ g τ)
    (ho : ∀ τ, g (Function.extend e w τ) = g τ) :
    ∑ τ, M.part β τ * g τ ≤ cost A T r β *
      ∑ τ, M.part β τ * g τ * (if τ ∘ e = w then (1:ℝ) else 0) :=
  insertion M β hβ e w g hg ho

/-- Area-normalized intensity of an exactly isolated absorption line. -/
theorem packed_line {ι κ S T A I V : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] [Fintype T] [Fintype V]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] [DecidableEq V] {r : ℕ} [Fintype I]
    (M : LocalBox A S ι r) (B : Probe T κ)
    (e : I → T ↪ S) (p : I → V ↪ S) (w : V → A)
    (hd : ∀ i j, i ≠ j → ∀ t u, e i t ≠ e j u)
    (hs : ∀ τ i, τ ∘ p i = w → Splits (M.block τ) B (e i))
    (β : ℝ) (hβ : 0 < β) (x : ℝ) :
    Fintype.card I * B.opt β 1 (point x) / (Fintype.card S * cost A V r β) ≤ M.avg β (point x) :=
  packed M B e p w hd hs β hβ _ (point_nonneg x)

/-- Total physical current and the finite contact sum. -/
theorem contact_rule {ι S : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {P : Probe S ι} (W : Words S ι m P) (β : ℝ) :
    P.J 1 = Complex.I • comm (energy P.E) W.X ∧
    raw β P.E (P.J 1) 1 = Real.pi / 2 * ∑ j,
      Real.exp (-β*P.E j) * (comm W.X (comm (energy P.E) W.X) j j).re :=
  ⟨W.velocity, by rw [W.velocity,raw_contact β _ _ W.self]⟩

/-- Existence of a weak accumulation point before imposing isolation. -/
theorem optical_bulk {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype A] [Nonempty A] {r : ℕ} (M : Plane A Q r) (β : ℝ) (hβ : 0 < β) :
    ∃ ν, Bulk (boxes M β) ν :=
  bulk_exists M hβ

/-- Every bright line survives, and an open gap or poles exclude a positive pointwise DC. -/
theorem theorem_islands {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype A] [Nonempty A] {r : ℕ} (M : Plane A Q r) (h : Islands M)
    (β : ℝ) (hβ : 0 < β) :
    (∃ ν, Bulk (boxes M β) ν) ∧ ∀ μ, Bulk (boxes M β) μ → IslandResult M β μ :=
  ⟨bulk_exists M hβ,fun _ hμ => conclusion M hβ h hμ⟩

/-- All three edge charges and all neutral spins are retained in the logical coordinates. -/
theorem M_edges :
    Function.Bijective (fun z : Bool × Spin => physical z.1 z.2) ∧
    (∀ a s, charge a s = occ (physical a s).1 + rightN a s ∧
      orderX a s 0 = (rightN a s - occ (physical a s).1) * sg (s 1) * sg (s 2) * sg (s 3)) ∧
    ∀ s c, physical false (changeSpin s c) =
      ((physical false s).2.1,(physical false s).1,
       if c = 1 then !s 1 else s 1, if c = 2 then !s 2 else s 2,
       if c = 3 then !s 3 else s 3) ∧ rightN false s = (1 + ∏ d, sg (s d)) / 2 :=
  ⟨edgeEquiv.bijective,fun _ _ => ⟨physical_charge _ _,first_order _ _⟩,
    fun _ _ => ⟨physical_hop _ _,right_good _⟩⟩

/-- Static free energy, stiffness, physical current and contact in every sector. -/
theorem M_twist (μ β : ℝ) {L : ℕ} [NeZero L] (θ : Fields L) :
    staticFree μ β θ = staticFree μ β (0 : Fields L) ∧ stiffness μ β θ = 0 ∧
    ∀ a : Cuts L, (ringH μ a).IsHermitian ∧
      (∀ ξ, Z β (modes (twist μ a ξ)).1 = Z β (modes (ringH μ a)).1) ∧
      ∀ x y, twistSlope μ a x y 0 = -(Complex.I • comm (ringH μ a) (ringP a)) x y ∧
        HasDerivAt (twistSlope μ a x y)
          (comm (ringP a) (comm (ringH μ a) (ringP a)) x y) (0 : ℝ) :=
  ⟨(phaseStatic μ β θ).1,(phaseStatic μ β θ).2,fun a =>
      ⟨ringH_herm μ a,twist_partition μ β a,phaseResponse μ a⟩⟩

/-- The full two-dimensional trace per unit area reduces to a single row per length. -/
theorem M_volume (μ : ℝ) {β : ℝ} (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s =
      (rowM μ (n+3)).opt β (s.indicator 1) / ((n+3:ℕ) : ℝ) :=
  per_row μ hb n s

/-- All positive temperatures and all weak bulk limits share the same countable atoms. -/
theorem M_thermal {μ : ℝ} (hμ : InWindow μ) :
    (∃ u, ThermalSelection μ u) ∧
    ∃ C : Set ℝ, C.Countable ∧ C ⊆ Ioi 0 ∧
      ∀ β, 0 < β → ∀ ν, Bulk (opticalM μ β) ν → Hot C ν :=
  ⟨selections hμ,lights μ,lights_countable μ,lights_pos μ,
    fun _ hb _ hv => hot_result hμ hb hv⟩

/-- Every choice of finite-temperature bulk limits cools to the joint weak limit. -/
theorem M_cooling {μ : ℝ} (hμ : InWindow μ) :
    ∃ ν : Spectrum,
      Tendsto (fun p : ℝ × ℕ => opticalM μ p.1 p.2) atTop (𝓝 ν) ∧
      ∀ u : ℝ → Spectrum, ThermalSelection μ u → Tendsto u atTop (𝓝 ν) := by
  obtain ⟨ν,_,h,_⟩ := slab_cools hμ
  exact ⟨ν,h,fun _ hu => selection_cools h hu⟩

/-- The unprojected torus obeys the positive-frequency polarization optical formula. -/
theorem M_polarization (μ : ℝ) {β : ℝ} (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s =
      polarizationSum β (torusM μ (n+3)) s / ((n+3:ℕ):ℝ)^2 :=
  polarization_identity μ hb n s

/-- Inverse-square moment and total-mass bounds for finite fragments, including boundary fields and uncut rings. -/
theorem M_fragment {L : ℕ} (a : Cuts L) (V : Row L → ℝ) {β : ℝ} (hb : 0 < β) :
    let H := energy V - quantum a
    let ν := (table H (ringP a)).light β
    comm (ringP a) (comm H (ringP a)) = quantum a ∧
    (∫ x, (x^2)⁻¹ ∂(ν:Measure ℝ)) ≤ Real.pi*β*(L:ℝ)^2 ∧
      mass ν univ ≤ 2*Real.pi*L :=
  ⟨row_contact a V,segment_estimate a V hb⟩

/-- The flat product gives the two convergent canonical Barnes products. -/
theorem M_amplitude :
    (∀ z : ℝ, |z| = 1/2 → Summable (barnesTerm z)) ∧
    Tendsto flatAmplitude atTop (𝓝 (barnesAtOnePlus (-1/2)*barnesAtOnePlus (1/2))) :=
  ⟨fun _ hz => barnes_sum hz,barnes_value⟩

/-- One Hamiltonian: positive band and pointwise DC limits at zero temperature, failure of positive-temperature pointwise DC, and distinct reversed band-cooling limits. -/
theorem M_counterexample :
    ∃ (A : ℝ) (ν : Spectrum) (g : ℝ → ℝ),
    let σ := Real.pi / 2 * A^4
    A = barnesAtOnePlus (-1/2) * barnesAtOnePlus (1/2) ∧
    0 < A ∧ Tendsto flatAmplitude atTop (𝓝 A) ∧ 0 < σ ∧
    LowDensity ν g ∧ g 0 = σ ∧ Drude ν = 0 ∧
    (∀ x ∈ Ioo (0:ℝ) 1, Boundary ν x (g x)) ∧ BandDC ν σ ∧ PointDC ν σ ∧
    ∀ μ, InWindow μ →
      Tendsto (fun p : ℝ × ℕ => opticalM μ p.1 p.2) atTop (𝓝 ν) ∧
      (∃ u, ThermalSelection μ u) ∧
      (∃ C : Set ℝ, C.Countable ∧ C ⊆ Ioi 0 ∧ DenseLines C 1 ∧
        ∀ β, 0 < β → ∀ ρ, Bulk (opticalM μ β) ρ →
          Hot C ρ ∧ ∀ v, ¬ PointDC ρ v) ∧
      (∀ v, ¬ PointIII μ v ∧ ¬ FullIII μ v) ∧
      ∀ u, ThermalSelection μ u → Tendsto u atTop (𝓝 ν) ∧
        (∀ Ω ∈ Ioo (0:ℝ) 1, Tendsto (fun β => band (u β) Ω) atTop (𝓝 (band ν Ω))) ∧
        (∀ v, BandFirst u v ↔ v = 0) ∧ (∀ v, CoolingFirst u v ↔ v = σ) :=
  full_counterexample

end Thermal
