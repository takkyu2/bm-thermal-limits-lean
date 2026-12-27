module

public import Thermal.InverseScale

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def responseAt (A x : ℝ) (z : ShapePair) :=
  let s := inverseScale x z
  coefficient A * (pairSpeed s z * Real.exp (psi s z) / pairVel s z)

def lowDensity (A : ℝ) (m : ProbabilityMeasure ShapePair) (x : ℝ) :=
  ∫ z, responseAt A x z ∂(m:Measure ShapePair)

lemma jac_pos (x : ℝ) (z : ShapePair) : 0 < pairVel (inverseScale x z) z :=
  lt_of_lt_of_le (by positivity) (pair_floor (inverse_mem x z) z).1

lemma response_cont (A : ℝ) : Continuous (Function.uncurry (responseAt A)) := by
  have hp : Continuous (fun p : ℝ × ShapePair => (inverseScale p.1 p.2,p.2)) :=
    inverse_cont.prodMk continuous_snd
  exact continuous_const.mul (((pairSpeed_cont.comp hp).mul (psi_cont.comp hp).rexp).div
    (pairVel_cont.comp hp) (fun p => (jac_pos p.1 p.2).ne'))

lemma density_cont (A : ℝ) (m : ProbabilityMeasure ShapePair) : Continuous (lowDensity A m) :=
  int_both (responseAt A) (response_cont A) continuous_const

lemma density_zero_eq (A : ℝ) (m : ProbabilityMeasure ShapePair) :
    lowDensity A m 0 = coefficient A := by
  have hz (z : ShapePair) : responseAt A 0 z = coefficient A := by
    simp [responseAt,speed_zero,vel_zero,Real.pi_ne_zero]
  simp [lowDensity,hz]

lemma density_pos {A : ℝ} (ha : 0 < A) (m : ProbabilityMeasure ShapePair) (x : ℝ) :
    0 < lowDensity A m x := by
  have hp (z : ShapePair) : 0 < responseAt A x z := by
    have hv := jac_pos x z
    have h₀ := hv.trans_le (pair_floor (inverse_mem x z) z).2
    unfold responseAt coefficient
    positivity
  have hc : Continuous (responseAt A x) :=
    (response_cont A).comp (continuous_const.prodMk continuous_id')
  have hs : Function.support (responseAt A x) = univ := Set.eq_univ_of_forall fun z => (hp z).ne'
  rw [lowDensity,integral_pos_iff_support_of_nonneg (fun z => (hp z).le)
    (continuous_int hc _),hs,measure_univ]
  exact zero_lt_one

lemma profile_change (A : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (h₁ : ∀ x, 1 ≤ x → f x = 0) (z : ShapePair) :
    (∫ s in Ioc (0:ℝ) (1/8), profile A f s z) =
      ∫ x in Ioc (0:ℝ) 1, f x * responseAt A x z := by
  let g (x : ℝ) := f x * responseAt A x z
  have hg : Continuous g :=
    hf.mul ((response_cont A).comp (continuous_id'.prodMk continuous_const))
  have hv : Continuous (fun s => pairVel s z) :=
    pairVel_cont.comp (continuous_id'.prodMk continuous_const)
  have ht := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1/8)
    (fun s _ => soft_hasDeriv s z) hv.continuousOn hg
  have hu : (∫ x in (1:ℝ)..softEnergy (1/8) z, g x) = 0 := by
    rw [intervalIntegral.integral_of_le (soft_ceiling z).le]
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun x hx => by unfold g; rw [h₁ x hx.1.le,zero_mul]
  rw [soft_zero,← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 1) (hg.intervalIntegrable 1 _),hu,add_zero] at ht
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/8),
    ← intervalIntegral.integral_of_le zero_le_one]
  refine Eq.trans (intervalIntegral.integral_congr ?_) ht
  intro s hs
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/8)] at hs
  simp only [profile,Function.comp_apply,g]
  rcases le_total 1 (softEnergy s z) with h|h
  · simp [h₁ _ h]
  · have h₀ : 0 < pairVel s z := lt_of_lt_of_le (by positivity) (pair_floor hs z).1
    simp only [responseAt,inverse_soft hs z h]
    field_simp

end Thermal
