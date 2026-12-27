module

public import Thermal.Mass

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped NNReal ENNReal
namespace Thermal

/-- Weak compactness from two explicit uniform estimates. -/
lemma tight_bulk (μ : ℕ → Spectrum) (C B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ n, mass (μ n) univ ≤ C)
    (ht : ∀ n (R : ℝ), 0 < R → mass (μ n) (Icc (-R) R)ᶜ ≤ B/R^2) :
    ∃ ν, Bulk μ ν := by
  let v (n : ℕ) := (n:ℝ)+1
  let u (n : ℕ) := (B / (v n)^2).toNNReal
  let K (n : ℕ) := Icc (-v n) (v n)
  have hv (n : ℕ) : 0 < v n := by unfold v; positivity
  have hu : Tendsto u atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simp only [u,Real.coe_toNNReal _ (div_nonneg hB (sq_nonneg _)),NNReal.coe_zero]
    have ht' : Tendsto v atTop atTop := by
      apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
      intro i
      exact le_add_of_nonneg_right zero_le_one
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht')
  have hc := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (K := K) C.toNNReal hu (fun _ => isCompact_Icc) (.inl inferInstance)
  have hp : ∀ n, (μ n).mass ≤ C.toNNReal ∧ ∀ k, μ n (K k)ᶜ ≤ u k := by
    intro n
    constructor
    · exact NNReal.coe_le_coe.mp ((hm n).trans (Real.le_coe_toNNReal _))
    · intro k
      exact NNReal.coe_le_coe.mp ((ht n _ (hv k)).trans (Real.le_coe_toNNReal _))
  obtain ⟨ν,_,hv⟩ := hc.exists_clusterPt (f := map μ atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hp)))
  exact ⟨ν,hv⟩

lemma Bulk.lower_closed {μ : ℕ → Spectrum} {ν : Spectrum} (h : Bulk μ ν)
    {s : Set ℝ} (hs : IsClosed s) {b : ℝ} (hb : ∀ᶠ n in atTop, b ≤ mass (μ n) s) :
    b ≤ mass ν s := by
  let F := 𝓝 ν ⊓ map μ atTop
  have _ : NeBot F := h
  have hv : Tendsto (id : Spectrum → Spectrum) F (𝓝 ν) := tendsto_id.mono_left inf_le_left
  apply (ENNReal.ofReal_le_ofReal_iff (mass_nn ν s)).mp
  rw [coe_mass]
  apply le_trans _ (FiniteMeasure.limsup_measure_closed_le_of_tendsto hv hs)
  have hb' : ∀ᶠ m in F, b ≤ mass m s :=
    (show ∀ᶠ m in map μ atTop, b ≤ mass m s from eventually_map.mpr hb).filter_mono inf_le_right
  refine le_limsup_of_le (by isBoundedDefault) ?_
  intro c hc
  obtain ⟨m,hm,hc'⟩ := (hb'.and hc).exists
  exact (ENNReal.ofReal_le_ofReal hm).trans (by rw [coe_mass]; exact hc')

lemma Bulk.zero_open {μ : ℕ → Spectrum} {ν : Spectrum} (h : Bulk μ ν)
    {s : Set ℝ} (hs : IsOpen s) (hb : ∀ᶠ n in atTop, mass (μ n) s = 0) :
    mass ν s = 0 := by
  let F := 𝓝 ν ⊓ map μ atTop
  have _ : NeBot F := h
  have hv : Tendsto (id : Spectrum → Spectrum) F (𝓝 ν) := tendsto_id.mono_left inf_le_left
  have hb' : ∀ᶠ m in F, mass m s = 0 :=
    (show ∀ᶠ m in map μ atTop, mass m s = 0 from eventually_map.mpr hb).filter_mono inf_le_right
  apply le_antisymm _ (mass_nn _ _)
  change (↑(ν s) : ℝ) ≤ 0
  rw [← NNReal.coe_zero, NNReal.coe_le_coe]
  apply FiniteMeasure.apply_le_of_tendsto_of_isOpen hv hs
  filter_upwards [hb'] with m hm
  exact le_of_eq (NNReal.coe_eq_zero.mp hm)

end Thermal
