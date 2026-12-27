module

public import Thermal.HotUpper
public import Thermal.Tight

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

open scoped NNReal ENNReal

lemma cap_compact (B : Measure ℝ) [IsFiniteMeasure B] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set ℝ, IsCompact K ∧ B.real Kᶜ ≤ ε := by
  obtain ⟨K,_,hk,h⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top B _) (ENNReal.ofReal_pos.mpr hε).ne'
  rw [show (univ : Set ℝ) \ K = Kᶜ by ext; simp] at h
  refine ⟨K,hk,?_⟩
  simpa only [Measure.real_def, ENNReal.toReal_ofReal hε.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le

variable {X : ℕ → Spectrum} {B : Measure ℝ} [IsFiniteMeasure B] {r : ℕ → ℝ}

lemma cap_tight (h : ∀ n s, mass (X n) s ≤ B.real s + r n) (hr : Tendsto r atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ K : Set ℝ, IsCompact K ∧ ∀ n, mass (X n) Kᶜ ≤ ε := by
  obtain ⟨K,hK,hm⟩ := cap_compact B (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (half_pos hε)))
  choose ks hk H using fun n => cap_compact (X n : Measure ℝ) hε
  refine ⟨K ∪ (⋃ i ∈ Finset.range N, ks i),
    hK.union ((Finset.range N).isCompact_biUnion fun i _ => hk i),fun n => ?_⟩
  by_cases hn : n < N
  · refine (mass_mono _ (compl_subset_compl.mpr (subset_union_of_subset_right ?_ K))).trans (H n)
    exact subset_biUnion_of_mem (Finset.mem_range.mpr hn)
  · refine (h _ _).trans ?_
    have hg := (measureReal_mono (μ := B) (compl_subset_compl.mpr
      (subset_union_left (s := K) (t := ⋃ i ∈ Finset.range N, ks i)))).trans hm
    linarith [hN n (le_of_not_gt hn)]

lemma cap_cluster (h : ∀ n s, mass (X n) s ≤ B.real s + r n)
    (hn : ∀ n, 0 ≤ r n) (hr : Summable r) :
    ∃ ν, Bulk X ν := by
  let v (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hp (n : ℕ) : 0 < v n := by unfold v; positivity
  have ht : Tendsto v atTop (𝓝 0) := by
    apply Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  choose K hk H using fun n => cap_tight h hr.tendsto_atTop_zero (hp n)
  let u n := (v n).toNNReal
  have hu : Tendsto u atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa only [u,Real.coe_toNNReal _ (hp _).le,NNReal.coe_zero] using ht
  let C := B.real univ + ∑' n, r n
  have hc := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (K := K) C.toNNReal hu hk (.inl inferInstance)
  have he : ∀ n, (X n).mass ≤ C.toNNReal ∧ ∀ k, X n (K k)ᶜ ≤ u k := by
    intro n
    constructor
    · refine NNReal.coe_le_coe.mp ((h n univ).trans ?_)
      exact (add_le_add_right (hr.le_tsum n (fun j _ => hn j)) _).trans (Real.le_coe_toNNReal C)
    · intro k
      exact NNReal.coe_le_coe.mp ((H k n).trans (Real.le_coe_toNNReal _))
  obtain ⟨ν,_,hv⟩ := hc.exists_clusterPt (f := map X atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall he)))
  exact ⟨ν,hv⟩

lemma Bulk.upper_open {ν : Spectrum} (hv : Bulk X ν)
    {s : Set ℝ} (hs : IsOpen s) {b : ℝ} (hb : ∀ᶠ n in atTop, mass (X n) s ≤ b) :
    mass ν s ≤ b := by
  let F := 𝓝 ν ⊓ map X atTop
  have _ : NeBot F := hv
  have hx : Tendsto (id : Spectrum → Spectrum) F (𝓝 ν) := tendsto_id.mono_left inf_le_left
  have hb' : ∀ᶠ m in F, mass m s ≤ b :=
    (show ∀ᶠ m in map X atTop, mass m s ≤ b from eventually_map.mpr hb).filter_mono inf_le_right
  obtain ⟨m,hm⟩ := hb.exists
  have h0 := (mass_nn _ _).trans hm
  refine le_trans ?_ (Real.coe_toNNReal _ h0).le
  apply NNReal.coe_le_coe.mpr
  apply FiniteMeasure.apply_le_of_tendsto_of_isOpen hx hs
  filter_upwards [hb'] with m h
  exact NNReal.coe_le_coe.mp (h.trans (Real.le_coe_toNNReal _))

lemma Bulk.dominated {ν : Spectrum} (hv : Bulk X ν)
    (h : ∀ n s, mass (X n) s ≤ B.real s + r n) (hr : Tendsto r atTop (𝓝 0)) :
    (ν : Measure ℝ) ≤ B := by
  have ho (U : Set ℝ) (hu : IsOpen U) : (ν : Measure ℝ) U ≤ B U := by
    have hle : mass ν U ≤ B.real U := by
      apply le_of_forall_pos_le_add
      intro ε hε
      exact hv.upper_open hu ((hr.eventually (gt_mem_nhds hε)).mono fun n hn =>
        (h n U).trans (add_le_add_right hn.le _))
    rw [← coe_mass]
    simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top B U)] using
      ENNReal.ofReal_le_ofReal hle
  apply Measure.le_iff.mpr
  intro s _
  by_contra! hlt
  obtain ⟨U,hu,hU,hle⟩ := s.exists_isOpen_lt_of_lt _ hlt
  exact hle.not_ge ((measure_mono hu).trans (ho U hU))

lemma exists_hot {μ β : ℝ} (hμ : InWindow μ) (hb : 0 < β) :
    ∃ ν, Bulk (opticalM μ β) ν := by
  have := cap_finite hμ hb
  exact cap_cluster (volume_upper hμ hb) (fun _ => residue_nn hb _)
    ((summable_nat_add_iff 3).mpr (residue_sum hb))

lemma dominated_hot {μ β : ℝ} (hμ : InWindow μ) (hb : 0 < β) {ν : Spectrum}
    (hv : Bulk (opticalM μ β) ν) : (ν : Measure ℝ) ≤ capM μ β := by
  have := cap_finite hμ hb
  exact hv.dominated (volume_upper hμ hb)
    ((summable_nat_add_iff 3).mpr (residue_sum hb)).tendsto_atTop_zero

end Thermal
