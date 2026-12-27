module

public import Thermal.Speed

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma wave_hasDeriv (s : ℝ) (x : SiteShape) :
    HasDerivAt (fun t => t * waveSpeed t x) (waveDeriv s x) s := by
  by_cases h : x.2.val = 0
  · simpa [h,waveSpeed,waveDeriv] using (hasDerivAt_id' s).mul_const (4*Real.pi)
  have he : (fun t => t * waveSpeed t x) =
      fun t => 4 * Real.sin (Real.pi*t*x.2.val) / x.2.val := by
    funext t
    rw [eq_div_iff h,← waveSpeed_eq]; ring
  rw [he]
  convert (((((hasDerivAt_id' s).const_mul Real.pi).mul_const x.2.val).sin).const_mul
    (4:ℝ)).div_const x.2.val using 1
  unfold waveDeriv; field_simp

lemma side_hasDeriv (s : ℝ) (p : Shape) :
    HasDerivAt (fun t => t * speed t p) (velocity s p) s := by
  have h (t : ℝ) : Continuous (fun x => t * waveSpeed t x) :=
    continuous_const.mul (waveSpeed_cont.comp (continuous_const.prodMk continuous_id'))
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=(p.prob:Measure SiteShape)) (x₀:=s) (s:=Set.univ)
    (F:=fun t x => t * waveSpeed t x) (F':=waveDeriv)
    (bound:=fun _ => 4*Real.pi)
    univ_mem (Eventually.of_forall (fun t => (h t).aestronglyMeasurable))
    (continuous_int (h s) _) ((waveDeriv_cont.comp
      ((continuous_const (y:=s)).prodMk continuous_id')).aestronglyMeasurable)
    (Eventually.of_forall fun x t _ => by
      rw [Real.norm_eq_abs,waveDeriv,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    (integrable_const _) (Eventually.of_forall fun x t _ => wave_hasDeriv t x)
  simpa only [integral_const_mul,speed,velocity] using he.2

lemma soft_hasDeriv (s : ℝ) (z : ShapePair) :
    HasDerivAt (fun t => softEnergy t z) (pairVel s z) s := by
  simpa only [softEnergy,pairSpeed,pairVel,mul_add,Pi.add_def] using
    (side_hasDeriv s z.1).add (side_hasDeriv s z.2)

def scales := Icc (0:ℝ) (1/8)

lemma wave_floor {s : ℝ} (hs : s ∈ scales) (x : SiteShape) :
    2*Real.pi ≤ waveDeriv s x ∧ waveDeriv s x ≤ waveSpeed s x := by
  have h₀ := hs.1
  have h₁ := hs.2
  have h₂ := x.2.property.1
  have h₃ := x.2.property.2
  have ha : 0 ≤ Real.pi*s*x.2.val := by positivity
  have hb : Real.pi*s*x.2.val ≤ Real.pi/3 := by
    have : s*x.2.val ≤ 1/3 := by nlinarith
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left this Real.pi_pos.le]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) hb
  rw [Real.cos_pi_div_three] at hc
  constructor
  · unfold waveDeriv; nlinarith [Real.pi_pos]
  · exact mul_le_mul_of_nonneg_left (Real.cos_le_sinc (by
      rw [abs_of_nonneg ha]; linarith [Real.pi_pos])) (by positivity)

lemma side_floor {s : ℝ} (hs : s ∈ scales) (p : Shape) :
    2*Real.pi ≤ velocity s p ∧ velocity s p ≤ speed s p := by
  have hv : Integrable (waveDeriv s) (p.prob:Measure SiteShape) :=
    continuous_int (waveDeriv_cont.comp (continuous_const.prodMk continuous_id')) _
  have hu : Integrable (waveSpeed s) (p.prob:Measure SiteShape) :=
    continuous_int (waveSpeed_cont.comp (continuous_const.prodMk continuous_id')) _
  refine ⟨?_,integral_mono hv hu (fun x => (wave_floor hs x).2)⟩
  simpa [velocity] using integral_mono (integrable_const (2*Real.pi)) hv
    (fun x => (wave_floor hs x).1)

lemma pair_floor {s : ℝ} (hs : s ∈ scales) (z : ShapePair) :
    4*Real.pi ≤ pairVel s z ∧ pairVel s z ≤ pairSpeed s z := by
  unfold pairVel pairSpeed
  constructor <;> linarith [(side_floor hs z.1).1,(side_floor hs z.1).2,
    (side_floor hs z.2).1,(side_floor hs z.2).2]

lemma soft_ceiling (z : ShapePair) : 1 < softEnergy (1/8) z := by
  obtain ⟨ha,hb⟩ := pair_floor (s:=1/8) (by norm_num [scales]) z
  rw [softEnergy]; linarith [Real.pi_gt_three]

end Thermal
