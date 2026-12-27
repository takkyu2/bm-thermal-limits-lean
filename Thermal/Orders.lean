module

public import Thermal.WeakBand

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {μ : ℝ} {ν : Spectrum} {g : ℝ → ℝ} {u : ℝ → Spectrum}

lemma LowDensity.interval_pos (h : LowDensity ν g) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) : 0 < mass ν (Ioo a b) := by
  have hs : Ioo a b ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha.le hb
  have hi : IntegrableOn g (Ioo a b) volume :=
    (h.1.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he : Function.support g = univ := eq_univ_of_forall fun x => (h.2.1 x).ne'
  rw [h.mass_eq isOpen_Ioo.measurableSet hs,setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => (h.2.1 x).le) hi,he,univ_inter]
  exact isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hab)

lemma LowDensity.dense (h : LowDensity ν g) (hμ : InWindow μ)
    (hc : Tendsto (slab μ) atTop (𝓝 ν)) : DenseLines (lights μ) 1 := by
  obtain ⟨u,hu⟩ := selections hμ
  intro a b ha hab hb
  have ht := weak_open (selection_cools hc hu) isOpen_Ioo (h.interval_pos ha hab hb)
  obtain ⟨β,hβ,hp⟩ := ((eventually_gt_atTop (0:ℝ)).and ht).exists
  have hs := (hot_result hμ hβ (hu β hβ)).1
  by_contra hh
  have hi : Ioo a b ⊆ (lights μ)ᶜ := fun x hx h₀ => hh ⟨x,hx,h₀⟩
  exact hp.ne' ((mass_zero_iff _ _).mpr (measure_mono_null hi hs))

lemma LowDensity.cool_band (h : LowDensity ν g) (ht : Tendsto u atTop (𝓝 ν))
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun β => Thermal.band (u β) x) atTop (𝓝 (Thermal.band ν x)) :=
  (weak_Ioc ht hx.1 (h.no_atom zero_lt_one) (h.no_atom hx.2)).div_const _

lemma LowDensity.cool_first (h : LowDensity ν g) (ht : Tendsto u atTop (𝓝 ν)) :
    CoolingFirst u (g 0) := ⟨Thermal.band ν,fun _ hx => h.cool_band ht hx,h.band⟩

lemma band_first (hμ : InWindow μ) (hu : ThermalSelection μ u) :
    BandFirst u 0 :=
  ⟨fun _ => 0,fun β hβ => (hot_result hμ hβ (hu β hβ)).2.2.2.2.2.1,tendsto_const_nhds⟩

lemma BandFirst.unique {x y : ℝ} (h : BandFirst u x) (h' : BandFirst u y) : x = y := by
  obtain ⟨b,hb,hx⟩ := h
  obtain ⟨c,hc,hy⟩ := h'
  apply tendsto_nhds_unique (hx.congr' _) hy
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact tendsto_nhds_unique (hb β hβ) (hc β hβ)

lemma CoolingFirst.unique {x y : ℝ} (h : CoolingFirst u x) (h' : CoolingFirst u y) : x = y := by
  obtain ⟨b,hb,hx⟩ := h
  obtain ⟨c,hc,hy⟩ := h'
  apply tendsto_nhds_unique (hx.congr' _) hy
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with Ω hΩ
  exact tendsto_nhds_unique (hb Ω hΩ) (hc Ω hΩ)

end Thermal
