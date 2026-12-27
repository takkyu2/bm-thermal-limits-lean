module

public import Thermal.Mirror

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ν : Spectrum} {α : Type} {l : Filter α} {X : α → Spectrum} {m : ℕ → ℝ}

lemma cap_cluster_mom (hx : MapClusterPt ν l X) (hc : ∀ᶠ i in l, Capped (X i))
    (hm : ∀ k, Tendsto (fun i => evenMoment (X i) k) l (𝓝 (m k))) :
    Capped ν ∧ ∀ k, evenMoment ν k = m k := by
  obtain ⟨U,hu,ht⟩ := mapClusterPt_iff_ultrafilter.mp hx
  have he (k : ℕ) := cap_lim ht (hc.filter_mono hu) k ((hm k).mono_left hu)
  refine ⟨⟨?_,fun k => (he k).1,?_⟩,fun k => (he k).2⟩
  · have hz : ν (Iio 0) ≤ 0 := by
      apply FiniteMeasure.apply_le_of_tendsto_of_isOpen ht isOpen_Iio
      filter_upwards [hc.filter_mono hu] with i hi
      exact (NNReal.coe_eq_zero.mp hi.pos).le
    exact NNReal.coe_eq_zero.mpr (nonpos_iff_eq_zero.mp hz)
  · intro k
    rw [(he k).2]
    exact le_of_tendsto ((hm k).mono_left hu)
      ((hc.filter_mono hu).mono fun i hi => hi.bound k)

lemma determined (hc : ∀ᶠ i in l, Capped (X i)) (hν : Capped ν)
    (hm : ∀ k, Tendsto (fun i => evenMoment (X i) k) l (𝓝 (evenMoment ν k))) :
    Tendsto X l (𝓝 ν) := by
  obtain ⟨K,hK,h⟩ := cap_compacts
  apply hK.tendsto_nhds_of_unique_mapClusterPt (hc.mono (fun i hi => h _ hi))
  intro ρ _ hx
  obtain ⟨hρ,hm'⟩ := cap_cluster_mom hx hc hm
  exact hρ.unique hν hm'

lemma determined_exists [l.NeBot] (hc : ∀ᶠ i in l, Capped (X i))
    (hm : ∀ k, Tendsto (fun i => evenMoment (X i) k) l (𝓝 (m k))) :
    ∃ ν, Capped ν ∧ (∀ k, evenMoment ν k = m k) ∧ Tendsto X l (𝓝 ν) := by
  obtain ⟨K,hK,h⟩ := cap_compacts
  obtain ⟨ν,_,hx⟩ := hK.exists_clusterPt (f := map X l)
    (le_principal_iff.mpr (eventually_map.mpr (hc.mono (fun i hi => h _ hi))))
  obtain ⟨hν,hv⟩ := cap_cluster_mom (ν := ν) hx hc hm
  exact ⟨ν,hν,hv,determined hc hν (fun k => by rw [hv]; exact hm k)⟩

variable {μ : ℝ}
def slab (μ : ℝ) (p : ℝ × ℕ) := opticalM μ p.1 p.2

lemma beta_up : Tendsto (fun p : ℝ × ℕ => p.1) atTop atTop := by
  refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b,0),fun _ h => h.1⟩
lemma n_up : Tendsto (fun p : ℝ × ℕ => p.2) atTop atTop := by
  refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(0,b),fun _ h => h.2⟩

lemma slab_cools (hμ : InWindow μ) :
    ∃ ν, Capped ν ∧ Tendsto (slab μ) atTop (𝓝 ν) ∧
      ∀ k : ℕ, ∀ t : ℕ → Bool,
        Tendsto (fun n => Real.pi/8 * refMom μ (2*k+1) (n+3) (t n))
          atTop (𝓝 (evenMoment ν k)) := by
  choose v hv using Scene.local_cold μ
  have hc : ∀ᶠ p in (atTop : Filter (ℝ × ℕ)), Capped (slab μ p) :=
    (beta_up.eventually (eventually_gt_atTop 0)).mono fun _ h => hot_cap hμ h _
  obtain ⟨ν,hν,hm,hh⟩ := determined_exists (m := fun k => Real.pi/8 * v k) hc
    (fun k => joint_mom hμ beta_up n_up (hv k))
  refine ⟨ν,hν,hh,fun k t => ?_⟩
  rw [hm k]
  have hn : Tendsto (fun i : ℕ => i+3) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) tendsto_id
  exact (reference_sample hμ hn (hv k) t).const_mul _

lemma selection_cools (h : Tendsto (slab μ) atTop (𝓝 ν)) {u : ℝ → Spectrum}
    (hu : ThermalSelection μ u) : Tendsto u atTop (𝓝 ν) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
  intro f
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨⟨b,n⟩,hb⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (h f) _ (half_pos he))
  refine eventually_atTop.mpr ⟨max b 1,fun β hβ => ?_⟩
  have hp : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hβ)
  obtain ⟨U,hU,ht⟩ := mapClusterPt_iff_ultrafilter.mp (hu β hp)
  have hy := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht f).dist
    (tendsto_const_nhds (x := ∫ x, f x ∂(ν:Measure ℝ)))
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto hy
  refine Eventually.filter_mono hU (eventually_atTop.mpr ⟨n,fun i hi => ?_⟩)
  exact (hb (β,i) ⟨(le_max_left _ _).trans hβ,hi⟩).le

end Thermal
