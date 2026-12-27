module

public import Thermal.LowRep
public import Thermal.AlmostEvery

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def standardCauchy (y : ℝ) := Real.pi⁻¹ * (1+y^2)⁻¹

lemma density_scale (f : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ w, poisson t (x-w)*f w) =
      ∫ y, standardCauchy y * f (x+t*y) := by
  let h (w : ℝ) := poisson t (x-w)*f w
  have hs : (∫ y, t*h (x+t*y)) = ∫ w, h w := by
    rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => h (x+y)) t,
      integral_add_left_eq_self h x,smul_eq_mul,abs_of_pos (inv_pos.mpr ht),
      ← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  refine hs.symm.trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [h,poisson,standardCauchy,sub_add_cancel_left,neg_sq,mul_pow,
    show t^2*y^2+t^2 = t^2*(1+y^2) by ring]
  field_simp

lemma cauchy_test {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun t => ∫ w in Ioo (0:ℝ) 1, poisson t (x-w)*g w)
      (𝓝[>] 0) (𝓝 (g x)) := by
  let f := (Ioo (0:ℝ) 1).indicator g
  have hm : Measurable f := hg.measurable.indicator measurableSet_Ioo
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hg.continuousOn
  have hb : 0 ≤ B := le_trans (norm_nonneg _) (hB x (Ioo_subset_Icc_self hx))
  have hf (w : ℝ) : ‖f w‖ ≤ B := by
    by_cases hw : w ∈ Ioo (0:ℝ) 1
    · simpa [f,hw] using hB w (Ioo_subset_Icc_self hw)
    simp [f,hw,hb]
  have hc : Continuous standardCauchy := by
    unfold standardCauchy; fun_prop (disch := intros; positivity)
  have hi : Integrable standardCauchy volume := integrable_inv_one_add_sq.const_mul _
  have he : (∫ y, standardCauchy y * g x) = g x := by
    unfold standardCauchy
    rw [integral_mul_const,integral_const_mul,integral_univ_inv_one_add_sq,
      inv_mul_cancel₀ Real.pi_ne_zero,one_mul]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun t => ∫ y, standardCauchy y * f (x+t*y)) (𝓝[>] 0)
      (𝓝 (∫ y, standardCauchy y * g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖standardCauchy y‖*B)
      (Eventually.of_forall fun t => (hc.measurable.mul (hm.comp
        (show Measurable (fun y => x+t*y) by fun_prop))).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun y => ?_)
      (hi.norm.mul_const B) (Eventually.of_forall fun y => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
    · have hu := (ht.mul_const y).const_add x
      rw [zero_mul,add_zero] at hu
      refine (((hg.tendsto x).comp hu).const_mul (standardCauchy y)).congr' ?_
      filter_upwards [hu.eventually (isOpen_Ioo.mem_nhds hx)] with t htx
      simp only [Function.comp_apply,f,indicator_of_mem (show x+t*y ∈ Ioo (0:ℝ) 1 from htx)]
  rw [he] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [← density_scale f x ht',← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  by_cases hw : w ∈ Ioo (0:ℝ) 1 <;> simp [f,hw]

end Thermal
