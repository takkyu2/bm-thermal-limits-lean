module

public import Thermal.Inversion

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

lemma next_val (i : Fin L) :
    (i+1).val = if i.val + 1 = L then 0 else i.val + 1 := by
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  by_cases h : i.val + 1 = L
  · simp [h]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

lemma major_next (m : Major L) : m ≠ m+1 := by
  intro h
  have hL := Nat.pos_of_ne_zero (NeZero.ne L)
  have he := congrArg Fin.val h
  rw [next_val] at he
  split at he <;> omega

def stepSign (s : ℂ) (m : Major L) := if m.val + 1 = 2*L then s else 1


omit [DecidableEq ι] in
lemma commScalar (A B : Op ι) (s : ℂ) : comm A (s • B) = s • comm A B := by
  simp only [comm,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
omit [DecidableEq ι] in
lemma commSum {κ : Type} [Fintype κ] (A : Op ι) (B : κ → Op ι) :
    comm A (∑ i, B i) = ∑ i, comm A (B i) := by
  simp [comm,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

namespace Wire
variable (w : Wire ι L)
def jump (s : ℂ) (m : Major L) := stepSign s m • w.χ (m+1)
def quad (s : ℂ) := ∑ m, Complex.I • (w.χ m * w.jump s m)

lemma jump_anti (s : ℂ) (m : Major L) :
    w.χ m * w.jump s m + w.jump s m * w.χ m = 0 := by
  rw [jump,Matrix.mul_smul,Matrix.smul_mul,← smul_add,w.χCAR,
    ite_eq_right (major_next m),smul_zero]

lemma invert_jump (s : ℂ) (b : ℝ) (h : ∀ p : Major L, conj (ω L (grid b p) ^ (2*L)) = s)
    (m : Major L) : w.jump s m =
    (2 * amp L) • ∑ p : Major L,
      conj (ω L (grid b p)) • conj (ω L (grid b p) ^ m.val) • w.mode (grid b p) := by
  rw [jump,← w.inversion b (m+1),smul_comm,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul,smul_smul,next_val,stepSign]
  split
  · rename_i he
    rw [pow_zero,map_one,mul_one,← map_mul,← pow_succ',he,h]
  · rw [one_mul,pow_succ',map_mul]

def diagonalTerm (x : ℝ) :=
  (Complex.I * conj (ω L x)) • comm (w.mode x)ᴴ (w.mode x)

omit [NeZero L] in
lemma mode_cm (x : ℝ) (B : Op ι) :
    comm (w.mode x)ᴴ B =
      amp L • ∑ m : Major L, conj (ω L x ^ m.val) • comm (w.χ m) B := by
  simp only [mode,linM,comm,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,w.χherm,
    Complex.star_def,conj_amp,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,
    smul_sub,Finset.sum_sub_distrib]

lemma diagonal_sum (s : ℂ) (b : ℝ) (h : ∀ p : Major L, conj (ω L (grid b p) ^ (2*L)) = s) :
    w.quad s = ∑ p : Major L, w.diagonalTerm (grid b p) := by
  calc
    _ = ∑ m, (Complex.I/2) • comm (w.χ m) (w.jump s m) := by
      unfold quad
      refine Finset.sum_congr rfl fun m _ => ?_
      have he := eq_neg_of_add_eq_zero_right (w.jump_anti s m)
      rw [comm,he,sub_neg_eq_add,← two_smul ℂ,smul_smul,div_mul_cancel₀ _ (by norm_num)]
    _ = _ := by
      simp only [w.invert_jump s b h,commScalar,commSum,Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [diagonalTerm,w.mode_cm]
      simp only [Finset.smul_sum,smul_smul]
      exact Finset.sum_congr rfl fun m _ => by congr 1; ring

omit [NeZero L] in
lemma diag_congr (x y : ℝ) (h : ω L x = ω L y) :
    w.diagonalTerm x = w.diagonalTerm y := by simp [diagonalTerm,w.mode_congr h,h]

omit [NeZero L] in
lemma diag_pair (x : ℝ) :
    w.diagonalTerm x + w.diagonalTerm (-x) =
    (2*(Real.sin (angle L x):ℂ)) • comm (w.mode x)ᴴ (w.mode x) := by
  rw [diagonalTerm,diagonalTerm,← w.mode_adj,Matrix.conjTranspose_conjTranspose,ωneg,
    starRingEnd_self_apply,show comm (w.mode x) (w.mode x)ᴴ = -comm (w.mode x)ᴴ (w.mode x)
    by simp [comm],smul_neg,← sub_eq_add_neg,← sub_smul]
  congr 1
  rw [← mul_sub,← neg_sub,ω,phase_sub]
  linear_combination -(2*(Real.sin (angle L x):ℂ)) * Complex.I_sq

def disp (L : ℕ) (x : ℝ) : ℝ := 4 * Real.sin (angle L x)
def weighted (x : ℝ) (A : Op ι) : Op ι :=
  (disp L x:ℂ) • (Aᴴ * A) - ((disp L x/2 : ℝ):ℂ) • (1:Op ι)

lemma pair_weight (x : ℝ) :
    w.diagonalTerm x + w.diagonalTerm (-x) = weighted (L := L) x (w.mode x) := by
  rw [w.diag_pair,comm,weighted]
  have h := w.mode_unit x
  unfold anti at h
  rw [eq_sub_of_add_eq h]
  unfold disp
  push_cast
  module

lemma quad_NS :
    w.quad (-1) = ∑ j : Fin L, weighted (L := L) (ns j) (w.ann j) := by
  have h (p : Major L) : conj (ω L (grid (1/2) p) ^ (2*L)) = -1 := by
    rw [ωturn,grid,add_mul,phase_add,phase_nat,show (1:ℝ)/2*(2*Real.pi) = Real.pi by ring,
      phase_pi,one_mul,map_neg,map_one]
  rw [w.diagonal_sum _ _ h,ns_halves _ w.diag_congr]
  exact Finset.sum_congr rfl fun j _ => w.pair_weight _

lemma quad_R :
    w.quad 1 = ∑ j : Fin L, weighted (L := L) (ram j) (w.rAnn j) := by
  have h (p : Major L) : conj (ω L (grid 0 p) ^ (2*L)) = 1 := by
    rw [ωturn,grid,add_zero,phase_nat,map_one]
  rw [w.diagonal_sum _ _ h,ram_halves _ w.diag_congr]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · subst j
    simp [ram,diagonalTerm,w.mode_0,w.mode_L,comm,weighted,disp,angle]
  · rw [ite_eq_right hj,rAnn,ite_eq_right hj,w.pair_weight]

end Wire

end Thermal
