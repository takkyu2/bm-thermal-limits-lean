module

public import Thermal.CauchyDet

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]

def logSin (L : ℕ) (x : ℝ) := Real.log (Real.sin (x*arc L))
def logCos (L : ℕ) (x : ℝ) := Real.log (Real.cos (x*arc L))

@[simp] lemma logSin_zero (L : ℕ) : logSin L 0 = 0 := by simp [logSin]
@[simp] lemma logSin_neg (L : ℕ) (x : ℝ) : logSin L (-x) = logSin L x := by
  simp [logSin,Real.log_neg_eq_log]
@[simp] lemma logCos_zero (L : ℕ) : logCos L 0 = 0 := by simp [logCos]
@[simp] lemma logCos_neg (L : ℕ) (x : ℝ) : logCos L (-x) = logCos L x := by simp [logCos]
lemma logSin_swap (L : ℕ) (x y : ℝ) : logSin L (x-y) = logSin L (y-x) := by
  rw [← logSin_neg,neg_sub]
lemma logSin_addL (x : ℝ) : logSin L (x+L) = logCos L x := by
  have hh : L * arc L = Real.pi/2 := by linarith [arc_len L]
  rw [logSin,add_mul,hh,Real.sin_add_pi_div_two,logCos]
lemma logSin_subL (x : ℝ) : logSin L (x-L) = logCos L x := by
  have hh : L * arc L = Real.pi/2 := by linarith [arc_len L]
  rw [logSin,sub_mul,hh,Real.sin_sub_pi_div_two,Real.log_neg_eq_log,logCos]
lemma logSin_period (x : ℝ) : logSin L (x+2*L) = logSin L x := by
  rw [logSin,add_mul,arc_len,Real.sin_add_pi,Real.log_neg_eq_log,logSin]

omit [NeZero L] in
lemma chord (x y : ℝ) : ‖ω L x - ω L y‖ = 2 * |Real.sin ((x-y)*arc L)| := by
  let t := (x-y)/2
  let z := (x+y)/2
  have he : ω L x - ω L y = ω L z * (ω L t - ω L (-t)) := by
    rw [mul_sub,← ωadd,← ωadd,show z+t=x by unfold z t;ring,show z+-t=y by unfold z t;ring]
  rw [he,norm_mul,ωnorm,one_mul]
  have hh : ω L t - ω L (-t) = 2 * (Real.sin ((x-y)*arc L):ℂ) * Complex.I := by
    rw [ω,ω,phase_trig,phase_trig,angle_arc,angle_arc,
      show 2*t*arc L = (x-y)*arc L by unfold t;ring,
      show 2*(-t)*arc L = -((x-y)*arc L) by unfold t;ring,Real.cos_neg,Real.sin_neg,
      Complex.ofReal_neg]
    ring
  rw [hh,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  norm_num

omit [NeZero L] in
lemma chord_log {x y : ℝ} (h : ω L x ≠ ω L y) :
    Real.log ‖ω L x - ω L y‖ = Real.log 2 + logSin L (x-y) := by
  have hh := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [chord] at hh ⊢
  rw [Real.log_mul (by norm_num) (right_ne_zero_of_mul hh),Real.log_abs,logSin]

lemma roots_inj {x : Fin L → ℝ} (hx : Function.Injective x)
    (h : ∀ i, |x i| < L) : Function.Injective fun i => ω L (x i) := by
  intro i j he
  have hz : ω L (x i-x j) = 1 := by rw [ωsub,show ω L (x i) = ω L (x j) from he,ωunit]
  by_contra hh
  exact ωne_one (sub_ne_zero.mpr (mt (@hx i j) hh))
    ((abs_sub _ _).trans_lt (by linarith [h i,h j])) hz

lemma roots_r (S : Config L) : Function.Injective fun i => ω L (sram S i) := by
  have hh (i : Fin L) : |sram S i| = (i.val:ℝ) := by
    unfold sram ram; split <;> simp
  apply roots_inj
  · intro i j h
    have he := congrArg abs h
    rw [hh,hh] at he
    exact Fin.ext (by exact_mod_cast he)
  intro i
  rw [hh]
  exact_mod_cast i.isLt
lemma roots_ns : Function.Injective fun i : Fin L => ω L (ns i) := by
  apply roots_inj
  · intro i j h
    simpa [ns,Fin.ext_iff] using h
  exact fun i => by rw [abs_of_pos (ns_lo _)]; exact ns_hi _

end Thermal
