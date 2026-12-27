module

public import Thermal.ShiftGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]
lemma split_sin {x : ℝ} (hx : x ≠ 0) (hxL : |x| < 2*(L:ℝ)) :
    logSin L x = Real.log (arc L) + Real.log x + smoothSin (x/L) := by
  have hz := (arc_pos L).ne'
  have hb : x*arc L ≠ 0 := mul_ne_zero hx hz
  have hq : x/L*(Real.pi/2)=x*arc L := by unfold arc; ring

  have hp := Real.sinc_pos (x:=x*arc L) (by
    rw [abs_mul,abs_of_pos (arc_pos L),← arc_len L]
    exact mul_lt_mul_of_pos_right hxL (arc_pos L))
  rw [Real.sinc_of_ne_zero hb] at hp
  rw [smoothSin,hq,Real.sinc_of_ne_zero hb,logSin,Real.log_div
    (left_ne_zero_of_mul (show Real.sin (x*arc L) * (x*arc L)⁻¹ ≠ 0 by
      rw [← div_eq_mul_inv];exact hp.ne')) hb,Real.log_mul hx hz]
  ring

omit [NeZero L] in
lemma split_cos (x : ℝ) : logCos L x = smoothCos (x/L) := by
  rw [smoothCos,logCos,show x/L*(Real.pi/2) = x * arc L by unfold arc; ring]

lemma sine_both (i j : Fin L) : logSin L (ram i-ram j) - logSin L (ram i-ns j) =
    (Real.log ((i.val:ℝ)-j.val) - Real.log ((i.val:ℝ)-(j.val+1/2))) +
    (smoothSin (((i.val:ℝ)-j.val)/L + 0) -
      smoothSin (((i.val:ℝ)-j.val)/L + -(mesh L/2))) -
    (if i = j then Real.log (arc L) else 0) := by
  have h1 : ram i - ns j ≠ 0 := by
    intro h
    have he : (2:ℝ)*i.val = 2*j.val+1 := by unfold ram ns at h; linarith
    have hh : 2*i.val = 2*j.val+1 := by exact_mod_cast he
    omega
  have hh := Lpos L
  rw [split_sin h1 (abs_lt.mpr (by constructor <;> linarith [ram_hi i,ram_nn i,ns_lo j,ns_hi j]))]
  rw [show (ram i-ns j)/L = ((i.val:ℝ)-j.val)/L + -(mesh L/2) by unfold ram ns mesh;ring]
  by_cases hi : i = j
  · subst i
    simp [ram,ns]; ring
  have hz : ram i - ram j ≠ 0 := sub_ne_zero.mpr (by simpa [ram,Fin.ext_iff] using hi)
  rw [split_sin hz (abs_lt.mpr (by constructor <;> linarith [ram_hi i,ram_nn i,ram_hi j,ram_nn j])),ite_eq_right hi]
  unfold ram ns
  ring_nf

lemma norm_base (L : ℕ) [NeZero L] :
    Real.log (baseP L) = Real.log (Real.sqrt 2) + flatLog L +
      (gridAvg L smoothSin 0 - gridAvg L smoothSin (mesh L/2)) := by
  rw [log_base,← grid_even smoothSin_neg (mesh L/2)]
  have hh : sineSum (@ram L) ram - sineSum (@ram L) ns =
      (flatLog L + L*Real.log Real.pi) +
        (gridAvg L smoothSin 0 - gridAvg L smoothSin (-(mesh L/2))) - L*Real.log (arc L) := by
    rw [sineSum,sineSum,← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib,sine_both]
    simp only [flatLog,gridAvg,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [arc,Real.log_div Real.pi_pos.ne' (mul_ne_zero (by norm_num) (Lpos L).ne')] at hh
  linarith

def curveError (L : ℕ) := gridAvg L smoothSin 0 - gridAvg L smoothSin (mesh L/2)

lemma curve_limit : Tendsto (fun L => Real.exp (4*curveError L)) atTop (𝓝 (Real.pi/2)) := by
  have ht := ((grid_limit sin_regular smoothSin_neg).const_mul 4).rexp
  have he : smoothSin 1 = Real.log (Real.pi/2)⁻¹ := by
    rw [smoothSin,one_mul,Real.sinc_of_ne_zero Real.pi_div_two_pos.ne',Real.sin_pi_div_two,
      one_div]
  rw [smoothSin_zero,he,Real.log_inv,show 4 * (-(-Real.log (Real.pi/2) - 0)/4) =
    Real.log (Real.pi/2) by ring,Real.exp_log Real.pi_div_two_pos] at ht
  exact ht

lemma base_scale (L : ℕ) [NeZero L] :
    L*(baseP L)^4 = 4*(flatAmplitude L)^4 * Real.exp (4*curveError L) := by
  have hp : 0 < (4:ℝ)*(flatAmplitude L)^4 * Real.exp (4*curveError L) := by
    unfold flatAmplitude
    positivity
  apply Real.log_injOn_pos (mul_pos (Lpos L) (pow_pos (base_pos L) 4)) hp
  have h4 : Real.log 4 = 4 * Real.log (Real.sqrt 2) := by
    nth_rw 1 [show (4:ℝ) = (Real.sqrt 2)^4 by
      calc
        _ = ((Real.sqrt 2)^2)^2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        _ = _ := (pow_mul (Real.sqrt 2) 2 2).symm]
    rw [Real.log_pow,Nat.cast_ofNat]
  rw [Real.log_mul (Lpos L).ne' (pow_ne_zero _ (base_pos L).ne'),Real.log_pow,norm_base,
    Real.log_mul (left_ne_zero_of_mul hp.ne') (Real.exp_pos _).ne',flatAmplitude,Real.log_mul
      (by norm_num) (pow_ne_zero _ (Real.exp_pos _).ne'),Real.log_pow,Real.log_exp,
    Real.log_exp,h4,curveError]
  push_cast
  ring

def baseFactor (L : ℕ) := 4*(flatAmplitude L)^4 * Real.exp (4*curveError L)
lemma base_limit {A : ℝ} (ha : Tendsto flatAmplitude atTop (𝓝 A)) :
    Tendsto baseFactor atTop (𝓝 (2*Real.pi*A^4)) := by
  have ht := ((ha.pow 4).const_mul 4).mul curve_limit
  rw [show 4*A^4*(Real.pi/2) = 2*Real.pi*A^4 by ring] at ht
  exact ht

end Thermal
