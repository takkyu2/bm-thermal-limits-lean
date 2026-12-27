module

public import Thermal.Front

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ}

def argD (x : ℝ) : ℂ := (Real.pi:ℂ)*x*Complex.I

lemma argD_ne {x : ℝ} (h : x ≠ 0) : argD x ≠ 0 := by
  simp [argD,h,Real.pi_ne_zero,Complex.I_ne_zero]

lemma ω_exp (L : ℕ) (x : ℝ) :
    ω L x = Complex.exp (argD x * (1/(L:ℂ))) := by
  unfold ω phase angle argD
  push_cast
  congr 1
  ring

lemma ω_limit (x : ℝ) : Tendsto (fun n : ℕ => ω n x) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := argD x)).mul
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ))
  simpa [ω_exp,Function.comp_def] using (Complex.continuous_exp.tendsto _).comp h

lemma ω_rate (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ) * (ω n x - 1)) atTop (𝓝 (argD x)) := by
  have hh : Tendsto (fun n : ℕ => 1/(n:ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact one_div_ne_zero (by exact_mod_cast hn.ne')
  have hf : HasDerivAt (fun t : ℂ => Complex.exp (argD x*t)) (argD x) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (argD x)).cexp
  have he := (hasDerivAt_iff_tendsto_slope_zero.mp hf).comp hh
  simp only [Function.comp_def,zero_add,mul_zero,Complex.exp_zero,smul_eq_mul,
    one_div,inv_inv] at he
  simpa only [ω_exp,one_div] using he

lemma contraction_eq [NeZero L] (x : ℝ) :
    contraction L x * ((L:ℂ) * (ω L x - 1)) = ω L (x/2) * (phase (Real.pi*x) - 1) := by
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have he : (∑ j : Fin L, ω L (ns j * x)) = ω L (x/2) * ∑ i ∈ Finset.range L, (ω L x)^i := by
    rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ωpow,← ωadd,ns]
    congr 1
    ring
  have ht : (ω L x)^L = phase (Real.pi*x) := by
    have hp := Lpos L
    rw [ω,phase_cast,angle,mul_div_cancel₀ _ hp.ne']
  rw [contraction,he,← mul_assoc,mul_comm _ (L:ℂ),← mul_assoc,mul_inv_cancel₀ hL,one_mul,
    mul_assoc,geom_sum_mul,ht]

def contractLimit (x : ℝ) := if x = 0 then (1:ℂ) else (phase (Real.pi*x) - 1) / argD x

lemma contraction_limit (x : ℝ) :
    Tendsto (fun n : ℕ => contraction n x) atTop (𝓝 (contractLimit x)) := by
  by_cases hx : x = 0
  · subst x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hh : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [contractLimit,contraction,hh]
  have hh := ω_rate x
  have hg := ((ω_limit (x/2)).mul_const (phase (Real.pi*x)-1)).div hh (argD_ne hx)
  rw [one_mul,← show contractLimit x = _ from ite_eq_right hx] at hg
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hh.eventually (isOpen_ne.mem_nhds (argD_ne hx))]
    with n hn he
  have : NeZero n := ⟨hn.ne'⟩
  exact (div_eq_iff he).mpr (contraction_eq x).symm

end Thermal
