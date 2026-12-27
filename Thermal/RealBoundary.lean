module

public import Thermal.LineTest

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ν : Spectrum} {g : ℝ → ℝ}

lemma tails_zero (μ : Measure ℝ) [IsFiniteMeasure μ] {x d : ℝ} (hd : 0 < d)
    (hs : ∀ᵐ y ∂μ, d ≤ |x-y|) :
    Tendsto (fun t => ∫ y, poisson t (x-y) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (hi.div_const (Real.pi*d^2)).const_mul (μ.real univ)
  rw [zero_div,mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact integral_nonneg (fun _ => poisson_nn ht _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : (0:ℝ) < t := ht
  rw [← smul_eq_mul,← integral_const]
  refine integral_mono_ae (broad_int (⟨μ,inferInstance⟩:Spectrum) x hp) (integrable_const _) ?_
  exact hs.mono fun y hy => poisson_away hp hd hy

lemma LowDensity.real_boundary (h : LowDensity ν g) (hv : mass ν (Iio 0) = 0)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : Boundary ν x (g x) := by
  have hm : Tendsto (broad ν (-x)) (𝓝[>] 0) (𝓝 0) := by
    apply tails_zero _ hx.1
    have h₀ : ∀ᵐ y ∂(ν:Measure ℝ), y ∉ Iio (0:ℝ) := by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using (mass_zero_iff _ _).mp hv
    filter_upwards [h₀] with y hy
    exact (show x ≤ -(-x-y) by linarith [show 0 ≤ y from le_of_not_gt hy]).trans
      (neg_le_abs _)
  have hh : Tendsto (fun t => ∫ y in (Iio (1:ℝ))ᶜ, poisson t (x-y) ∂(ν:Measure ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    apply tails_zero _ (sub_pos.mpr hx.2)
    filter_upwards [ae_restrict_mem measurableSet_Iio.compl] with y hy
    exact (show 1-x ≤ -(x-y) by linarith [show 1 ≤ y from le_of_not_gt hy]).trans
      (neg_le_abs _)
  have ht := ((cauchy_test h.1 hx).add hh).add hm
  rw [add_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [broad_pair _ _ hp,broad,broad,← integral_add_compl measurableSet_Iio (broad_int ν x hp),
    h.2.2,integral_of_real_density h.1 h.2.1]

lemma LowDensity.point (h : LowDensity ν g) (hv : mass ν (Iio 0) = 0) :
    PointDC ν (g 0) := by
  refine ⟨g,?_,(h.1.tendsto _).mono_left nhdsWithin_le_nhds⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
  exact h.real_boundary hv hx

lemma LowDensity.band (h : LowDensity ν g) : BandDC ν (g 0) := by
  have hd := intervalIntegral.integral_hasDerivAt_right (h.1.intervalIntegrable 0 0)
    (h.1.stronglyMeasurable.stronglyMeasurableAtFilter) h.1.continuousAt
  apply ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE _)).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
  have hs : Ioc (0:ℝ) x ⊆ Ioo 0 1 := fun y hy => ⟨hy.1,hy.2.trans_lt hx.2⟩
  rw [slope_def_field,sub_zero,intervalIntegral.integral_same,sub_zero,
    intervalIntegral.integral_of_le hx.1.le,Thermal.band,h.mass_eq measurableSet_Ioc hs]

end Thermal
