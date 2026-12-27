module

public import Thermal.Orders
public import Thermal.Polarization
public import Thermal.Barnes

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma full_counterexample :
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
        (∀ v, BandFirst u v ↔ v = 0) ∧ (∀ v, CoolingFirst u v ↔ v = σ) := by
  obtain ⟨A,ha,hA⟩ := flat_limit
  obtain ⟨ν,hν,_,hv⟩ := spectral_cooling (μ:=3/5) (by norm_num [InWindow])
  obtain ⟨g,hg,h₀⟩ := vacuum_density hv ha hA
  have hb := hg.band
  have hp := hg.point hν.pos
  rw [h₀] at hb hp
  refine ⟨A,ν,g,tendsto_nhds_unique hA barnes_value,ha,hA,by positivity,hg,h₀,?_,fun _ hx => hg.real_boundary hν.pos hx,hb,hp,?_⟩
  · rw [Drude,hg.no_atom zero_lt_one,mul_zero]
  intro μ hμ
  obtain ⟨ξ,_,ht,hξ⟩ := spectral_cooling hμ
  have he := tendsto_nhds_unique hξ hv
  subst ξ
  have hd := hg.dense hμ ht
  refine ⟨ht,selections hμ,⟨lights μ,lights_countable μ,lights_pos μ,hd,?_⟩,?_,?_⟩
  · intro β hβ ρ hρ
    have hh := hot_result hμ hβ hρ
    exact ⟨hh,hot_no_point zero_lt_one hd hh⟩
  · exact fun v => ⟨no_III hμ zero_lt_one hd v,fun h => no_III hμ zero_lt_one hd v h.weak⟩
  intro u hu
  have hc := selection_cools ht hu
  have hx := band_first hμ hu
  have hy := hg.cool_first hc
  rw [h₀] at hy
  exact ⟨hc,fun _ hΩ => hg.cool_band hc hΩ,
    fun v => ⟨fun h => h.unique hx,fun he => he.symm ▸ hx⟩,
    fun v => ⟨fun h => h.unique hy,fun he => he.symm ▸ hy⟩⟩

end Thermal
