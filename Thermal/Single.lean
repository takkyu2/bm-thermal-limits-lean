module

public import Thermal.Ratio

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]

lemma pairS_edge (x y : ℝ) : pairS L x (L-y) = -pairC L x y := by
  rw [pairS,pairC,show x-(L-y)=x+y-L by ring,show x+(L-y)=x-y+L by ring,
    logSin_addL,logSin_subL]
  ring

lemma pairS_back (x y : ℝ) : pairS L (L-x) y = pairS L x (L-y) := by
  rw [pairS,pairS,show (L:ℝ)-x-y = -(x-(L-y)) by ring,
    show (L:ℝ)-x+y = -(x+(L-y))+2*L by ring,logSin_period,logSin_neg,logSin_neg]

lemma pairS_both (x y : ℝ) : pairS L (L-x) (L-y) = pairS L x y := by
  rw [pairS_back,sub_sub_cancel]

lemma single_mirror (x : ℝ) : logSingle L (L-x) = logSingle L x := by
  have hn (i : Fin L) : pairS L (L-x) (ns i) = pairS L x (ns i.rev) := by
    rw [pairS_back,ns_rev]
  have hr (i : Fin L) : pairS L (L-x) (ram i) = pairS L x (ram (-i)) := by
    by_cases h : i = 0
    · subst i; simp [pairS,ram]
    rw [pairS_back,ram_mirror h]
  rw [logSingle,logSingle,pairS_both,wholeRow,wholeRow]
  simp only [hn,hr]
  congr 1
  exact congrArg₂ (· - ·) (Equiv.sum_comp (Fin.revPerm (n:=L)) (fun i => pairS L x (ns i)))
    (Equiv.sum_comp (Equiv.neg (Fin L)) (fun i => pairS L x (ram i)))

lemma pairS_diff (x b : ℝ) :
    (∑ i : Fin L, pairS L (x+1) (i.val+b)) - (∑ i : Fin L, pairS L x (i.val+b)) =
      logSin L (x+1-b) - logCos L (x+1-b) + (logSin L (x+b) - logCos L (x+b)) := by
  let f (j : ℕ) := logSin L (x+1-b-j) + logSin L (x+b+j)
  rw [← Finset.sum_sub_distrib]
  have he (i : Fin L) : pairS L (x+1) (i.val+b) - pairS L x (i.val+b) = f i.val - f (i.val+1) := by
    unfold pairS f
    push_cast
    rw [show x+1-(i.val+b) = x+1-b-i.val by ring,show x-(i.val+b) = x+1-b-(i.val+1) by ring,
      show x+1+(i.val+b) = x+b+(i.val+1) by ring,show x+(i.val+b) = x+b+i.val by ring]
    ring
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)),Finset.sum_range_sub']
  simp [f,logSin_addL,logSin_subL]
  ring

def factorLog (L : ℕ) (j : ℝ) := logCos L (j-1) - logCos L (j-1/2) +
  logSin L (j-1/2) - logSin L j

lemma whole_diff (x : ℝ) :
    wholeRow L (x+1) = wholeRow L x + 2*factorLog L (x+1) +
      logSin L (x+1) + logCos L (x+1) - logSin L x - logCos L x := by
  have h0 := pairS_diff (L:=L) x 0
  simp only [add_zero,sub_zero] at h0
  have h1 := pairS_diff (L:=L) x (1/2)
  rw [show x+1-1/2 = x+1/2 by ring] at h1
  unfold wholeRow factorLog ram ns
  rw [show x+1-1/2=x+1/2 by ring,add_sub_cancel_right]
  linarith

lemma whole_nat (n : ℕ) :
    wholeRow L n = 2*(∑ j ∈ Finset.range n, factorLog L (j+1)) + logSin L n + logCos L n := by
  induction n with
  | zero => simp [wholeRow,pairS]
  | succ n ih =>
    rw [Nat.cast_succ,whole_diff,ih,Finset.sum_range_succ]; ring

lemma arc_short {x : ℝ} (hx : x < L) : x*arc L < Real.pi/2 := by
  linarith [mul_lt_mul_of_pos_right hx (arc_pos L),arc_len L]
lemma arc_sin {x : ℝ} (h0 : 0 < x) (hx : x < L) : 0 < Real.sin (x*arc L) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos h0 (arc_pos L)) (by linarith [arc_short hx,Real.pi_pos])
lemma arc_cos {x : ℝ} (h0 : 0 ≤ x) (hx : x < L) : 0 < Real.cos (x*arc L) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg h0 (arc_pos L).le, Real.pi_pos],arc_short hx⟩

lemma log_single {n : ℕ} (hn : 0 < n) (hl : n < L) :
    logSingle L n = -Real.log 2 + 2*(∑ j ∈ Finset.range n, factorLog L (j+1)) := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (n:ℝ) < L := by exact_mod_cast hl
  rw [logSingle,whole_nat,pairS,sub_self,logSin_zero,← two_mul,
    logSin,logSin,mul_assoc 2 _ (arc L),Real.sin_two_mul,Real.log_mul
      (mul_ne_zero (by norm_num) (arc_sin h0 h1).ne') (arc_cos h0.le h1).ne',
    Real.log_mul (by norm_num) (arc_sin h0 h1).ne']
  unfold logCos
  ring

end Thermal
