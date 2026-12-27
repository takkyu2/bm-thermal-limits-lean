module

public import Thermal.Mass

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

lemma poisson_nn {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ poisson η x := by
  unfold poisson
  positivity

lemma poisson_bound {η : ℝ} (hη : 0 < η) (x : ℝ) :
    poisson η x ≤ 1 / (Real.pi*η) := by
  rw [poisson,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg x)]

def kernel (ω η x : ℝ) := poisson η (ω-x) + poisson η (ω+x)

lemma kernel_nn {η : ℝ} (hη : 0 < η) (ω x : ℝ) : 0 ≤ kernel ω η x :=
  add_nonneg (poisson_nn hη _) (poisson_nn hη _)

lemma kernel_cts {η : ℝ} (hη : 0 < η) (ω : ℝ) : Continuous (kernel ω η) := by
  unfold kernel poisson
  fun_prop (disch := intros; positivity)

lemma kernel_bound {η : ℝ} (hη : 0 < η) (ω x : ℝ) :
    ‖kernel ω η x‖ ≤ 2*(1/(Real.pi*η)) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nn hη _ _),two_mul]
  exact add_le_add (poisson_bound hη _) (poisson_bound hη _)

lemma kernel_int (μ : Spectrum) {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    Integrable (kernel ω η) (μ : Measure ℝ) :=
  .of_bound (kernel_cts hη ω).aestronglyMeasurable _ (Eventually.of_forall (kernel_bound hη ω))

lemma weak_absorb {α : Type} {l : Filter α} {μ : α → Spectrum} {ν : Spectrum}
    (h : Tendsto μ l (𝓝 ν)) (ω : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i => absorb (μ i) ω η) l (𝓝 (absorb ν ω η)) := by
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (kernel ω η) (kernel_cts hη ω) _ (kernel_bound hη ω)
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h f

lemma atom_bound (μ : Spectrum) (ω : ℝ) {η : ℝ} (hη : 0 < η) :
    mass μ {ω} / Real.pi * η⁻¹ ≤ absorb μ ω η := by
  have hb : (∫ x in ({ω} : Set ℝ), kernel ω η x ∂(μ : Measure ℝ)) ≤ absorb μ ω η :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (kernel_nn hη ω))
      (kernel_int μ hη ω)
  apply le_trans _ hb
  rw [integral_singleton, smul_eq_mul, ← mass_real, kernel,sub_self]
  have h0 : mass μ {ω} / Real.pi * η⁻¹ = mass μ {ω} * poisson η 0 := by
    unfold poisson
    field_simp
    ring
  rw [h0]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (poisson_nn hη _)) (mass_nn _ _)

lemma atom_pole {μ : Spectrum} {ω : ℝ} (h : 0 < mass μ {ω}) :
    Tendsto (absorb μ ω) (𝓝[>] 0) atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos h Real.pi_pos))
  filter_upwards [self_mem_nhdsWithin] with η hη using atom_bound μ ω hη

lemma poisson_away {η d x : ℝ} (hη : 0 < η) (hd : 0 < d) (hx : d ≤ |x|) :
    poisson η x ≤ η / (Real.pi*d^2) := by
  unfold poisson
  apply div_le_div_of_nonneg_left hη.le (by positivity)
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  have h := pow_le_pow_left₀ hd.le hx 2
  rw [sq_abs] at h
  exact h.trans (le_add_of_nonneg_right (sq_nonneg _))

lemma no_support_boundary {μ : Spectrum} {ω d : ℝ} (hd : 0 < d)
    (h : ∀ᵐ x ∂(μ : Measure ℝ), d ≤ |ω-x| ∧ d ≤ |ω+x|) : Boundary μ ω 0 := by
  have ht : Tendsto (fun η : ℝ => mass μ univ * (2 * (η / (Real.pi*d^2))))
      (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((hi.div_const (Real.pi*d^2)).const_mul 2).const_mul (mass μ univ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact integral_nonneg (kernel_nn hη ω)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη' : 0 < η := hη
    have hi := kernel_int μ hη' ω
    rw [mass_real, ← smul_eq_mul, ← integral_const]
    refine integral_mono_ae hi (integrable_const _) ?_
    filter_upwards [h] with x hx
    rw [two_mul]
    exact add_le_add (poisson_away hη' hd hx.1) (poisson_away hη' hd hx.2)

lemma inside_gap {μ : Spectrum} (hn : mass μ (Iio 0) = 0)
    {δ : ℝ} (h : mass μ (Ioo 0 δ) = 0) {ω : ℝ} (hω : ω ∈ Ioo 0 δ) :
    Boundary μ ω 0 := by
  have hy := (mass_zero_iff _ _).mp hn
  have hz := (mass_zero_iff _ _).mp h
  apply no_support_boundary (lt_min hω.1 (sub_pos.mpr hω.2))
  have ha : ∀ᵐ x ∂(μ : Measure ℝ), x ∉ Iio (0:ℝ) := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hy
  have hb : ∀ᵐ x ∂(μ : Measure ℝ), x ∉ Ioo 0 δ := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
  filter_upwards [ha,hb] with x hx he
  have hx' : 0 ≤ x := le_of_not_gt hx
  refine ⟨?_,(min_le_left _ _).trans ((le_add_of_nonneg_right hx').trans (le_abs_self _))⟩
  rcases hx'.eq_or_lt with h0|h0
  · rw [← h0,sub_zero]
    exact (min_le_left _ _).trans (le_abs_self _)
  · have he' : δ ≤ x := le_of_not_gt fun hlt => he ⟨h0,hlt⟩
    apply (min_le_right _ _).trans
    linarith [neg_le_abs (ω-x)]

lemma Accumulating.no_point {μ : Spectrum} (h : Accumulating μ) (v : ℝ) : ¬ PointDC μ v := by
  rintro ⟨f,hf,_⟩
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf
  obtain ⟨ω,hw,_,hp⟩ := h δ hδ
  have hh : Tendsto (absorb μ ω) (𝓝[>] 0) (𝓝 (f ω)) := hd hw
  exact not_tendsto_nhds_of_tendsto_atTop hp _ hh

lemma no_dc {μ : Spectrum} (hn : mass μ (Iio 0) = 0) (h : Gap μ ∨ Accumulating μ)
    {v : ℝ} (hv : 0 < v) : ¬ PointDC μ v := by
  rcases h with ⟨δ,hδ,ha⟩|hp
  · rintro ⟨f,hf,ht⟩
    have he : f =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [hf,Ioo_mem_nhdsGT hδ] with x hx hm
      exact tendsto_nhds_unique hx (inside_gap hn ha hm)
    exact hv.ne' (tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds)
  · exact hp.no_point v

end Thermal
