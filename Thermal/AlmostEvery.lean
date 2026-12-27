module

public import Thermal.Dyadic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

open scoped ENNReal

lemma density_zero (ν : Spectrum) (hs : (ν : Measure ℝ).MutuallySingular volume) :
    ∀ᵐ x : ℝ, Tendsto (fun t : ℝ => mass ν (Metric.closedBall x (3*t)) * (1/(Real.pi*t)))
      (𝓝[>] 0) (𝓝 0) := by
  have he := Measure.rnDeriv_eq_zero_of_mutuallySingular hs
    (Measure.AbsolutelyContinuous.rfl : (volume : Measure ℝ) ≪ volume)
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (ν : Measure ℝ) volume,he] with x hx h0
  rw [h0, Pi.zero_apply] at hx
  have ht : Tendsto (fun t : ℝ => 3*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul 3
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (by norm_num) ht
  have hv := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hx.comp ht)).mul_const
    (6/Real.pi)
  rw [ENNReal.toReal_zero,zero_mul] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [Function.comp_apply,ENNReal.toReal_div,Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*(3*t)),mass_real,Measure.real_def]
  field_simp
  ring

lemma broad_zero (ν : Spectrum) (hs : (ν : Measure ℝ).MutuallySingular volume) :
    ∀ᵐ x : ℝ, Tendsto (broad ν x) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [density_zero ν hs] with x hx
  refine contract_zero _ _ (fun t ht => integral_nonneg (fun _ => poisson_nn ht _)) ?_ ?_ hx
  · intro d hd
    refine ⟨mass ν univ * (1/(Real.pi*d)),fun t ht => ?_⟩
    have hp := hd.trans_le ht
    rw [mass_real,← smul_eq_mul,← integral_const]
    refine integral_mono (broad_int ν x hp) (integrable_const _) fun y => ?_
    exact (poisson_bound hp _).trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left ht Real.pi_pos.le))
  · intro t ht
    have h1 : Integrable ((Metric.closedBall x (3*t)).indicator (fun _ => 1/(Real.pi*t)))
        (ν : Measure ℝ) := (integrable_const _).indicator measurableSet_closedBall
    have h2 := (broad_int ν x (show 0 < 2*t by positivity)).const_mul (3/4:ℝ)
    have h := integral_mono (broad_int ν x ht) (h1.add h2) (fun y => dyadic_bound x y ht)
    simpa only [broad,Pi.add_apply,integral_add h1 h2,integral_indicator_const _ measurableSet_closedBall,
      integral_const_mul, smul_eq_mul,mass_real] using h

lemma broad_pair (ν : Spectrum) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    absorb ν x t = broad ν x t + broad ν (-x) t := by
  rw [broad,broad,← integral_add (broad_int ν _ ht) (broad_int ν _ ht)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [show -x-y = -(x+y) by ring]
  simp only [poisson,neg_sq]

lemma singular_boundary (ν : Spectrum) (hs : (ν : Measure ℝ).MutuallySingular volume) :
    ∀ᵐ x : ℝ, Boundary ν x 0 := by
  have he := broad_zero ν hs
  filter_upwards [he,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae he] with x hx h
  have ht := hx.add h
  rw [add_zero] at ht
  exact ht.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (broad_pair ν x ht).symm)

lemma thermal_ae {μ β : ℝ} (hμ : InWindow μ) (hb : 0 < β) {ν : Spectrum}
    (hv : Bulk (opticalM μ β) ν) : ∀ᵐ x : ℝ, Boundary ν x 0 :=
  singular_boundary ν (Measure.MutuallySingular.mk (thermal_support hμ hb hv).1
    ((lights_countable μ).measure_zero volume) (by simp))

end Thermal
