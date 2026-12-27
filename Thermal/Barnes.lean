module

public import Thermal.Flat

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma barnes_sum {z : ℝ} (hz : |z| = 1/2) : Summable (barnesTerm z) := by
  have ht := (summable_nat_add_iff (f:=fun n : ℕ => 1 / (n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply ht.of_norm_bounded
  intro n
  let a := (n:ℝ)+1
  have hp : 0 < a := by unfold a; positivity
  have h₁ : 1 ≤ a := by unfold a; simp
  have he : |-z/a| = (1/2)/a := by rw [abs_div,abs_neg,hz,abs_of_pos hp]
  have hh : (1/2)/a ≤ 1/2 := div_le_self (by norm_num) h₁
  have hx : |-z/a| < 1 := he.trans_lt (hh.trans_lt (by norm_num))
  have hl := Real.abs_log_sub_add_sum_range_le hx 2
  rw [he] at hl
  have hu : barnesTerm z n =
      a * ((∑ i ∈ Finset.range 2, (-z/a)^(i+1)/((i:ℝ)+1))+Real.log (1- -z/a)) := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,
      show (1:ℕ)+1=2 from rfl,pow_one,neg_div,sub_neg_eq_add]
    change a * Real.log (1+z/a) - z + z^2/(2*a) = _
    field_simp; ring
  rw [hu,Real.norm_eq_abs,abs_mul,abs_of_pos hp,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left hl hp.le).trans
  change a * (((1:ℝ)/2/a)^3/(1-1/2/a)) ≤ 1/a^2
  have h₀ : 0 < 1-1/2/a := by linarith
  have h₂ : 0 < a * 2 - 1 := by linarith
  field_simp
  linarith

lemma barnes_pair (n : ℕ) :
    barnesTerm (1/2) n + barnesTerm (-1/2) n =
      ((n:ℝ)+1) * (wallError (n+1) - wallError n) + 1/(4*((n:ℝ)+1)) := by
  have hm : 0 < 1+(-1:ℝ)/2/(n+1) := by
    rw [neg_div,neg_div,← sub_eq_add_neg,sub_pos,div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have he : Real.log (1+(1:ℝ)/2/(n+1)) + Real.log (1+(-1:ℝ)/2/(n+1)) =
      wallError (n+1) - wallError n := by
    rw [← Real.log_mul (by positivity) hm.ne',← neg_sub (wallError n),wall_diff,← Real.log_inv]
    congr 1
    field_simp
    ring
  simp only [barnesTerm,mul_inv_rev,div_eq_mul_inv]
  simp only [div_eq_mul_inv] at he
  linear_combination ((n:ℝ)+1) * he

lemma barnes_partial (n : ℕ) :
    ∑ i ∈ Finset.range n, (barnesTerm (1/2) i + barnesTerm (-1/2) i) =
      flatLog n + n*wallError n + (harmonic n:ℝ)/4 := by
  induction n with
  | zero => simp [flatLog]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,barnes_pair,flat_step,harmonic_succ]
    push_cast
    rw [one_div,mul_inv_rev]
    ring

lemma wall_scaled : Tendsto (fun n : ℕ => (n:ℝ)*wallError n) atTop (𝓝 (1/4)) := by
  have hh : Tendsto (fun _ : ℕ => (1:ℝ)/4) atTop (𝓝 (1/4)) := tendsto_const_nhds
  have hl := hh.sub (quarter_limit.comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (wall_lower n) (Nat.cast_nonneg _))
    simp only [Function.comp_apply,quarterRec,Nat.cast_succ]
    apply le_of_eq
    field_simp;ring
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (mul_le_mul_of_nonneg_left (wall_upper hn) (Nat.cast_nonneg _)).trans_eq
  rw [quarterRec]
  field_simp

lemma barnes_value : Tendsto flatAmplitude atTop
    (𝓝 (barnesAtOnePlus (-1/2)*barnesAtOnePlus (1/2))) := by
  have h₁ := barnes_sum (z:=1/2) (by norm_num)
  have h₂ := barnes_sum (z:=-1/2) (by norm_num)
  have h := (((h₁.hasSum.add h₂.hasSum).tendsto_sum_nat.sub wall_scaled).sub
    (Real.tendsto_harmonic_sub_log.div_const (4:ℝ))).rexp
  rw [barnesAtOnePlus,barnesAtOnePlus,← Real.exp_add]
  have ht : Tendsto flatAmplitude atTop (𝓝 (Real.exp
      (((∑' n, barnesTerm (1/2) n)+(∑' n, barnesTerm (-1/2) n)) - 1/4 -
        Real.eulerMascheroniConstant/4))) := by
    apply h.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [barnes_partial,flatAmplitude]
    congr 1
    ring
  convert ht using 2
  congr 1
  ring

end Thermal
