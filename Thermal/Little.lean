module

public import Thermal.Lights

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {μ β : ℝ} {ν : Spectrum}

lemma inverse_little (hi : Integrable invTwo (ν : Measure ℝ)) :
    Tendsto (fun t : ℝ => mass ν (Ioc 0 t) / t^2) (𝓝[>] 0) (𝓝 0) := by
  let f (t : ℝ) := (Ioc 0 t).indicator (fun _ => (t^2)⁻¹)
  have he (t : ℝ) : mass ν (Ioc 0 t) / t^2 = ∫ x, f t x ∂(ν : Measure ℝ) := by
    rw [mass_real,div_eq_mul_inv]
    unfold f
    rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul]
  simp_rw [he]
  have hv (t : ℝ) : Integrable (f t) (ν : Measure ℝ) :=
    (integrable_const _).indicator measurableSet_Ioc
  have hd (t x : ℝ) : ‖f t x‖ ≤ invTwo x := by
    by_cases hx : x ∈ Ioc 0 t
    · rw [show f t x = (t^2)⁻¹ from indicator_of_mem hx _,Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (sq_pos_of_pos hx.1) (pow_le_pow_left₀ hx.1.le hx.2 2)
    · simp [f,hx,invTwo_nn]
  have ht (x : ℝ) : Tendsto (fun t => f t x) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases hx : 0 < x
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with t ht
      simp [f,not_le.mpr (show t < x from ht)]
    · exact Eventually.of_forall fun t => by simp [f,hx]
  have hh := tendsto_integral_filter_of_dominated_convergence (F := f) (f := fun _ => 0)
    (l := 𝓝[>] (0:ℝ)) invTwo (Eventually.of_forall fun t => (hv t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ (hd t)) hi (ae_of_all _ ht)
  simpa only [integral_zero] using hh

lemma inverse_band (hi : Integrable invTwo (ν : Measure ℝ)) :
    Tendsto (band ν) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (inverse_little hi).mul (tendsto_id.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [band,id]
  field_simp

lemma thermal_inverse (hμ : InWindow μ) (hb : 0 < β) (hv : Bulk (opticalM μ β) ν) :
    Integrable invTwo (ν : Measure ℝ) := (cap_inverse hμ hb).mono_measure (dominated_hot hμ hb hv)

lemma thermal_drude (hμ : InWindow μ) (hb : 0 < β) (hv : Bulk (opticalM μ β) ν) :
    Drude ν = 0 := by
  have hs : ({0} : Set ℝ) ⊆ (lights μ)ᶜ := by
    rintro _ rfl
    exact fun h => (lt_irrefl (0:ℝ)) (lights_pos μ h)
  rw [Drude,(mass_zero_iff _ _).mpr (measure_mono_null hs (thermal_support hμ hb hv).1),mul_zero]

end Thermal
