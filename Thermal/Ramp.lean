module

public import Thermal.SwapInt

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def edgeRamp (n : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => clipOne ((n:ℝ)*(1-x)))
    (by unfold clipOne; fun_prop) 1 (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (clip_one _).1]; exact (clip_one _).2)

lemma edgeRamp_zero (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : edgeRamp n x = 0 := by
  change clipOne ((n:ℝ)*(1-x)) = 0
  have : (n:ℝ)*(1-x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [clipOne,max_eq_left ((min_le_left _ _).trans this)]

lemma ramp_test (μ : Measure ℝ) [IsFiniteMeasure μ] (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ x, (edgeRamp n * f) x ∂μ) atTop (𝓝 (∫ x in Iio (1:ℝ), f x ∂μ)) := by
  rw [← integral_indicator measurableSet_Iio]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (edgeRamp n * f).continuous.aestronglyMeasurable) (f.integrable μ).norm
  · intro n
    refine Eventually.of_forall fun x => ?_
    change ‖clipOne ((n:ℝ)*(1-x)) * f x‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs,abs_of_nonneg (clip_one _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (clip_one _).2
  refine Eventually.of_forall fun x => ?_
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ Iio (1:ℝ)
  · have ht : Tendsto (fun n : ℕ => (n:ℝ)*(1-x)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hx)
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    change (Iio (1:ℝ)).indicator (⇑f) x = clipOne ((n:ℝ)*(1-x))*f x
    rw [indicator_of_mem hx,clipOne,min_eq_right hn,max_eq_right zero_le_one,one_mul]
  refine Eventually.of_forall fun n => ?_
  change (Iio (1:ℝ)).indicator (⇑f) x = edgeRamp n x * f x
  rw [indicator_of_notMem hx,edgeRamp_zero n (le_of_not_gt hx),zero_mul]

lemma open_test_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : BoundedContinuousFunction ℝ ℝ, (∀ x, 0 ≤ f x) → (∀ x, 1 ≤ x → f x = 0) →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν) :
    μ.restrict (Iio 1) = ν.restrict (Iio 1) := by
  have hp (f : BoundedContinuousFunction ℝ ℝ) (hf : ∀ x, 0 ≤ f x) :
      (∫ x in Iio (1:ℝ), f x ∂μ) = ∫ x in Iio (1:ℝ), f x ∂ν := by
    apply tendsto_nhds_unique (ramp_test μ f)
    apply (ramp_test ν f).congr'
    exact Eventually.of_forall fun n =>
      (h (edgeRamp n * f) (fun x => mul_nonneg (clip_one ((n:ℝ)*(1-x))).1 (hf x))
        (fun x hx => by change edgeRamp n x * f x = 0; rw [edgeRamp_zero n hx,zero_mul])).symm
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let c := BoundedContinuousFunction.const ℝ ‖f‖
  have he := hp (f+c) (fun x => by
    change (0:ℝ) ≤ f x + ‖f‖
    linarith [neg_le_abs (f x),show |f x| ≤ ‖f‖ from f.norm_coe_le_norm x])
  change (∫ x in Iio (1:ℝ), f x + c x ∂μ) = ∫ x in Iio (1:ℝ), f x + c x ∂ν at he
  rw [integral_add (f.integrable _) (c.integrable _),integral_add (f.integrable _)
    (c.integrable _),hp c (fun _ => norm_nonneg f)] at he
  exact add_right_cancel he

end Thermal
