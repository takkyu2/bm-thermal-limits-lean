module

public import Thermal.PartPower

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma average_step (m : Powers) (n : ℕ) :
    ((n:ℝ)+1-totalPower m) * averageAt (n+1) (monomial m) ≤
      (n+1:ℝ) * averageAt n (monomial m) := by
  have ht : ((n:ℝ)+1-totalPower m) * sumAt (n+1) (monomial m) ≤
      (n+1/2:ℝ) * sumAt n (monomial m) := by
    rw [flow_sum,sumAt,sumAt,Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hl,hd⟩ := level_iff.mp hp
    rw [mul_left_comm]
    have he := mono_drift hl m
    rw [hd,Nat.cast_succ] at he
    exact mul_le_mul_of_nonneg_left he (multiW_pos _).le
  rw [averageAt,averageAt,half_succ]
  have hi := half_pos' n
  field_simp
  linarith

lemma bern_shift (d : ℕ) {x : ℝ} (hx : 0 < x) :
    (x+d)*x^d ≤ x*(x+1)^d := by
  have h : -2 ≤ 1/x := by linarith [one_div_pos.mpr hx]
  have he := one_add_mul_le_pow h d
  rw [show 1+1/x=(x+1)/x by field_simp,div_pow] at he
  field_simp at he
  linarith

def shiftedMean (m : Powers) (n : ℕ) :=
  averageAt n (monomial m) / ((n:ℝ)+1-totalPower m)^totalPower m

lemma shifted_antitone (m : Powers) (n : ℕ) (hn : totalPower m ≤ n) :
    shiftedMean m (n+1) ≤ shiftedMean m n := by
  let x := (n:ℝ)+1-totalPower m
  have hx : 0 < x := by
    have hh : (totalPower m:ℝ) ≤ n := by exact_mod_cast hn
    unfold x; linarith
  have he := average_step m n
  change x * _ ≤ _ at he
  have he1 := mul_le_mul_of_nonneg_right he (pow_pos hx (totalPower m)).le
  have hb := bern_shift (totalPower m) hx
  rw [show x+totalPower m = (n:ℝ)+1 by unfold x;ring] at hb
  have he2 := mul_le_mul_of_nonneg_left hb
    (average_nn n (f:=monomial m) (fun p _ => mono_nn m p))
  rw [shiftedMean,shiftedMean,
    show ((n+1:ℕ):ℝ)+1-totalPower m = x+1 by unfold x;push_cast;ring]
  rw [div_le_div_iff₀ (pow_pos (by linarith : 0<x+1) _) (pow_pos hx _)]
  apply le_of_mul_le_mul_left _ hx
  change x * (averageAt (n+1) (monomial m) * x^totalPower m) ≤ _
  linarith

lemma mono_limit (m : Powers) :
    ∃ y : ℝ, Tendsto (fun n : ℕ => averageAt n (monomial m)/(n:ℝ)^totalPower m) atTop (𝓝 y) := by
  let d := totalPower m
  have ha : Antitone (fun n => shiftedMean m (n+d)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [Nat.succ_add]
    exact shifted_antitone m _ (Nat.le_add_left d n)
  have hb : BddBelow (range (fun n => shiftedMean m (n+d))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    refine div_nonneg (average_nn _ (fun p _ => mono_nn m p)) (pow_nonneg ?_ _)
    dsimp only [d]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ht := (tendsto_add_atTop_iff_nat (f:=shiftedMean m) d).mp (tendsto_atTop_ciInf ha hb)
  have hu := ((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(1:ℝ)-d)).div_atTop tendsto_natCast_atTop_atTop)).pow d
  have he := ht.mul hu
  rw [add_zero,one_pow,mul_one] at he
  refine ⟨_,he.congr' ?_⟩
  filter_upwards [eventually_gt_atTop d] with n hn
  have hn' : (d:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hs : 0 < (n:ℝ)+1-d := by linarith
  change averageAt n (monomial m) / ((n:ℝ)+1-d)^d * (1 + (1-(d:ℝ))/n)^d =
    averageAt n (monomial m) / (n:ℝ)^d
  rw [show 1+(1-(d:ℝ))/n = ((n:ℝ)+1-d)/n by field_simp;ring,div_pow]
  field_simp

end Thermal
