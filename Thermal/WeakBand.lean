module

public import Thermal.RealBoundary
public import Thermal.Thermal

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ν : Spectrum} {g : ℝ → ℝ} {α : Type} {l : Filter α} {X : α → Spectrum}

lemma weak_open (hv : Tendsto X l (𝓝 ν)) {s : Set ℝ} (hs : IsOpen s)
    {c : ℝ} (hc : c < mass ν s) : ∀ᶠ i in l, c < mass (X i) s := by
  by_contra he
  have hf : ∃ᶠ i in l, mass (X i) s ≤ c := by
    intro hu
    exact he (hu.mono fun _ hi => lt_of_not_ge hi)
  let F := l ⊓ 𝓟 {i | mass (X i) s ≤ c}
  have ht : NeBot F := frequently_iff_neBot.mp hf
  have hb : ∀ᶠ i in F, mass (X i) s ≤ c := eventually_inf_principal.mpr
    (Eventually.of_forall fun _ h => h)
  obtain ⟨i,hi⟩ := hb.exists
  have ha : 0 ≤ c := (mass_nn _ _).trans hi
  apply hc.not_ge
  refine le_trans ?_ (Real.coe_toNNReal _ ha).le
  apply NNReal.coe_le_coe.mpr
  exact FiniteMeasure.apply_le_of_tendsto_of_isOpen
    (hv.mono_left (show F ≤ l from inf_le_left)) hs
    (hb.mono fun j hj => NNReal.coe_le_coe.mp (hj.trans (Real.le_coe_toNNReal _)))

lemma weak_closed (hv : Tendsto X l (𝓝 ν)) {s : Set ℝ} (hs : IsClosed s)
    {c : ℝ} (hc : mass ν s < c) : ∀ᶠ i in l, mass (X i) s < c := by
  have ht : Tendsto (fun i => mass (X i) univ) l (𝓝 (mass ν univ)) :=
    ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto ν).comp hv
  let d := (c - mass ν s)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hc)
  have hd' : mass ν (sᶜ) - d < mass ν (sᶜ) := sub_lt_self _ hd
  filter_upwards [weak_open hv hs.isOpen_compl hd',
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))] with i hi hj
  rw [mass_real,mass_real,measureReal_compl hs.measurableSet,measureReal_compl hs.measurableSet] at hi
  simp only [d,mass_real] at hi hc hj ⊢
  linarith

lemma weak_Ioc (hv : Tendsto X l (𝓝 ν)) {a b : ℝ} (hab : a < b)
    (ha : mass ν {a} = 0) (hb : mass ν {b} = 0) :
    Tendsto (fun i => mass (X i) (Ioc a b)) l (𝓝 (mass ν (Ioc a b))) := by
  have h₁ : mass ν (Ioo a b) = mass ν (Ioc a b) := by
    rw [← Ioo_union_right hab,mass_real,mass_real]
    have h : ∀ᵐ x ∂(ν:Measure ℝ), x ∉ ({b}:Set ℝ) := by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using (mass_zero_iff _ _).mp hb
    apply measureReal_congr
    filter_upwards [h] with x hx using (or_iff_left hx).symm
  have h₂ : mass ν (Ioc a b) = mass ν (Icc a b) := by
    rw [← Ioc_union_left hab.le,mass_real,mass_real]
    have h : ∀ᵐ x ∂(ν:Measure ℝ), x ∉ ({a}:Set ℝ) := by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using (mass_zero_iff _ _).mp ha
    apply measureReal_congr
    filter_upwards [h] with x hx using (or_iff_left hx).symm
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact (weak_open hv isOpen_Ioo (hc.trans_eq h₁.symm)).mono fun _ hi =>
      hi.trans_le (mass_mono _ Ioo_subset_Ioc_self)
  intro c hc
  exact (weak_closed hv isClosed_Icc (h₂.symm.trans_lt hc)).mono fun _ hi =>
    lt_of_le_of_lt (mass_mono _ Ioc_subset_Icc_self) hi

end Thermal
