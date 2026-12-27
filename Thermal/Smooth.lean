module

public import Thermal.Flat

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def smoothSin (x : ℝ) := Real.log (Real.sinc (x*(Real.pi/2)))
def smoothCos (x : ℝ) := Real.log (Real.cos (x*(Real.pi/2)))

def RegularOn (f : ℝ → ℝ) (r : ℝ) : Prop := ∀ x, |x| ≤ r → AnalyticAt ℝ f x
lemma sinc_analytic (x : ℝ) : AnalyticAt ℝ Real.sinc x := by
  rw [Real.sinc_eq_dslope]
  exact Real.analyticAt_sin.dslope _
lemma sin_regular : RegularOn smoothSin (3/2) := by
  intro x hx
  exact ((sinc_analytic _).comp (analyticAt_id.mul (analyticAt_const (v:=Real.pi/2)))).log
    (Real.sinc_pos (by
      change |x * (Real.pi/2)| < Real.pi
      rw [abs_mul,abs_of_pos Real.pi_div_two_pos]
      nlinarith [Real.pi_pos]))
lemma cos_regular : RegularOn smoothCos (3/4) := by
  intro x hx
  exact (Real.analyticAt_cos.comp (analyticAt_id.mul (analyticAt_const (v:=Real.pi/2)))).log
    (Real.cos_pos_of_mem_Ioo (by
      change x*(Real.pi/2) ∈ Ioo _ _
      rw [abs_le] at hx; constructor <;> nlinarith [Real.pi_pos]))
@[simp] lemma smoothSin_zero : smoothSin 0 = 0 := by simp [smoothSin]
@[simp] lemma smoothCos_zero : smoothCos 0 = 0 := by simp [smoothCos]
@[simp] lemma smoothSin_neg (x : ℝ) : smoothSin (-x) = smoothSin x := by simp [smoothSin,Real.sinc_neg]
@[simp] lemma smoothCos_neg (x : ℝ) : smoothCos (-x) = smoothCos x := by simp [smoothCos]

def ddSafe (f : ℝ → ℝ) (r x : ℝ) := deriv (deriv f) (max (-r) (min r x))
def boxMean (f : ℝ → ℝ) (r x a b : ℝ) :=
  ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, ddSafe f r (x + s*a + t*b)

variable {f : ℝ → ℝ} {r : ℝ}
lemma RegularOn.dd_cont (hf : RegularOn f r) (hr : 0 ≤ r) : Continuous (ddSafe f r) := by
  have ht : ContinuousOn (deriv (deriv f)) (Icc (-r) r) :=
    fun x hx => (hf x (abs_le.mpr hx)).deriv.deriv.continuousAt.continuousWithinAt
  exact ht.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun x => (projIcc (-r) r (by linarith) x).property)

lemma RegularOn.box_cont (hf : RegularOn f r) (hr : 0 ≤ r) :
    Continuous (fun p : ℝ × ℝ × ℝ => boxMean f r p.1 p.2.1 p.2.2) := by
  have hh := hf.dd_cont hr
  unfold boxMean
  fun_prop

lemma edge_integral {g : ℝ → ℝ} {x a : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℝ g (x+t*a)) :
    (∫ t in (0:ℝ)..1, deriv g (x+t*a)) * a = g (x+a) - g x := by
  have ha : ContinuousOn (fun t => deriv g (x+t*a)*a) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact (((h t ht).deriv.continuousAt.comp (f:=fun u => x+u*a)
      (by fun_prop)).mul continuousAt_const).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => g (x+u*a)) (deriv g (x+t*a)*a) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have he : HasDerivAt (fun u => x+u*a) a t := by
      simpa using ((hasDerivAt_id' t).mul_const a).const_add x
    exact (h t ht).differentiableAt.hasDerivAt.comp t he
  rw [← intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ha.intervalIntegrable)]
  simp

lemma RegularOn.box_eq (hf : RegularOn f r) (x a b : ℝ)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |x+s*a+t*b| ≤ r) :
    boxMean f r x a b * b * a = f (x+a+b) - f (x+a) - f (x+b) + f x := by
  have hh (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      (∫ t in (0:ℝ)..1, ddSafe f r (x+s*a+t*b)) * b =
        deriv f (x+b+s*a) - deriv f (x+s*a) := by
    rw [uIcc_of_le zero_le_one] at hs
    rw [show x+b+s*a=x+s*a+b by ring,← edge_integral (g:=deriv f)
      (a:=b) (x:=x+s*a) (fun t ht => (hf _ (h s hs t ht)).deriv)]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨hlo,hhi⟩ := abs_le.mp (h s hs t ht)
    change ddSafe f r (x+s*a+t*b) = deriv (deriv f) (x+s*a+t*b)
    rw [ddSafe,min_eq_right hhi,max_eq_right hlo]
  have h0 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : AnalyticAt ℝ f (x+s*a) :=
    hf _ (by simpa using h s hs 0 (by simp))
  have h1 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : AnalyticAt ℝ f (x+b+s*a) := by
    rw [show x+b+s*a=x+s*a+b by ring]
    exact hf _ (by simpa using h s hs 1 (by simp))
  have hi (z : ℝ) (hz : ∀ s ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (z+s*a)) :
      IntervalIntegrable (fun s => deriv f (z+s*a)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun s hs => ((hz s hs).deriv.continuousAt.comp (f:=fun u => z+u*a)
      (by fun_prop)).continuousWithinAt
  rw [boxMean,← intervalIntegral.integral_mul_const, intervalIntegral.integral_congr hh,
    intervalIntegral.integral_sub (hi _ h1) (hi _ h0),sub_mul,edge_integral h1,edge_integral h0,
    show x+b+a=x+a+b by ring]
  ring

def central (f : ℝ → ℝ) (r x h : ℝ) := boxMean f r (x-h) h h
lemma RegularOn.central_cont (hf : RegularOn f r) (hr : 0 ≤ r) :
    Continuous (fun p : ℝ × ℝ => central f r p.1 p.2) :=
  (hf.box_cont hr).comp (f:=fun p : ℝ × ℝ => (p.1-p.2,p.2,p.2)) (by fun_prop)

lemma RegularOn.central_eq (hf : RegularOn f r) {x h : ℝ} (hh : 0 ≤ h) (hx : |x|+h ≤ r) :
    central f r x h * h^2 = f (x+h) + f (x-h) - 2*f x := by
  have he := hf.box_eq (x-h) h h (by
    intro s hs t ht
    obtain ⟨hl,hu⟩ := abs_le.mp (show |x| ≤ r-h by linarith)
    obtain ⟨hs0,hs1⟩ := hs
    obtain ⟨ht0,ht1⟩ := ht
    rw [abs_le]
    constructor <;> nlinarith)
  rw [sub_add_cancel] at he
  rw [central,pow_two,← mul_assoc,he]
  ring


def evenKernel (f : ℝ → ℝ) (r u v : ℝ) := -2 * boxMean f r (-u-v) (2*u) (2*v)
lemma RegularOn.kernel_cont (hf : RegularOn f r) (hr : 0 ≤ r) :
    Continuous (fun p : ℝ × ℝ => evenKernel f r p.1 p.2) :=
  continuous_const.mul ((hf.box_cont hr).comp
    (f:=fun p : ℝ × ℝ => (-p.1-p.2,2*p.1,2*p.2)) (by fun_prop))

lemma RegularOn.kernel_eq (hf : RegularOn f r) (he : ∀ x, f (-x) = f x)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ r) :
    evenKernel f r u v * u * v = f (u-v) - f (u+v) := by
  have hh := hf.box_eq (-u-v) (2*u) (2*v) (by
    rintro s ⟨hs0,hs1⟩ t ⟨ht0,ht1⟩
    rw [abs_le]
    constructor <;> nlinarith)
  rw [show -u-v+2*u+2*v=u+v by ring,show -u-v+2*u=u-v by ring,
    show -u-v+2*v = -(u-v) by ring,show -u-v = -(u+v) by ring,he,he] at hh
  rw [evenKernel,show -u-v = -(u+v) by ring]
  linear_combination -hh/2

end Thermal
