module

public import Thermal.Reach

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

def nest (H : Op ι) : ℕ → Op ι → Op ι
  | 0, A => A
  | n+1, A => comm H (nest H n A)

omit [DecidableEq ι] in
lemma nest_succ (H A : Op ι) (n : ℕ) : nest H (n+1) A = comm H (nest H n A) := rfl

omit [DecidableEq ι] in
lemma nest_sum [Fintype κ] (H : Op ι) (n : ℕ) (A : κ → Op ι) :
    nest H n (∑ i, A i) = ∑ i, nest H n (A i) := by
  induction n with
  | zero => simp [nest]
  | succ n ih => simp only [nest_succ,ih,commSum]

lemma nest_reach (μ : ℝ) (a : Cuts L) (t : Bool) (i : Fin L) (n : ℕ) :
    Reach μ a t i (2*n) (nest (rowHam μ a t) n (spinO a i)) := by
  induction n with
  | zero => exact spin_reach _ _ _ _
  | succ n ih => rw [Nat.mul_succ]; exact ih.advance

def scaleN (n : ℕ) : ℝ := 160^n * n.factorial
lemma scaleN_nn (n : ℕ) : 0 ≤ scaleN n := by unfold scaleN; positivity
lemma scaleN_succ (n : ℕ) : scaleN (n+1) = 160*(n+1:ℝ)*scaleN n := by
  simp only [scaleN,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

variable {μ : ℝ}

lemma sum_around (i : Fin L) (r : ℕ) (A : Fin L → Op (Row L)) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ j, ‖A j‖ ≤ C) : ‖∑ j ∈ around i r, A j‖ ≤ (2*(r:ℝ)+1)*C := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := around i r) fun j _ => h j).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast around_le i r) hc

lemma nest_bound (hμ : InWindow μ) (a : Cuts L) (t : Bool) (i : Fin L) (n : ℕ) :
    ‖nest (rowHam μ a t) n (spinO a i)‖ ≤ scaleN n := by
  induction n with
  | zero => simpa [nest,scaleN] using spin_norm a i
  | succ n ih =>
    rw [nest_succ,(nest_reach _ _ _ _ _).expand,scaleN_succ]
    have he := scaleN_nn n
    refine (sum_around _ _ _ (2*20*scaleN n) (by positivity) ?_).trans ?_
    · exact fun j => (cm_bound _ _).trans (by gcongr; exact gate_bound hμ _ _ _)
    · push_cast
      rw [← mul_assoc _ (2*20)]
      apply mul_le_mul_of_nonneg_right _ he
      linarith

def localMoment (μ : ℝ) (a : Cuts L) (t : Bool) (n : ℕ) (i : Fin L) :=
  comm (wholeO a) (nest (rowHam μ a t) n (spinO a i))
def opticalMoment (μ : ℝ) (a : Cuts L) (t : Bool) (n : ℕ) :=
  comm (wholeO a) (nest (rowHam μ a t) n (wholeO a))

lemma local_sum (μ : ℝ) (a : Cuts L) (t : Bool) (n : ℕ) :
    opticalMoment μ a t n = ∑ i, localMoment μ a t n i := by
  simp only [opticalMoment,wholeO,nest_sum,commSum,localMoment]

lemma local_bound_n (hμ : InWindow μ) (a : Cuts L) (t : Bool) (n : ℕ) (i : Fin L) :
    ‖localMoment μ a t n i‖ ≤ scaleN (n+1) := by
  rw [localMoment,(nest_reach _ _ _ _ _).contract,scaleN_succ]
  have he := scaleN_nn n
  refine (sum_around _ _ _ (2*1*scaleN n) (by positivity) ?_).trans ?_
  · intro j
    apply (cm_bound _ _).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (spin_norm _ _) (by norm_num))
      (nest_bound hμ _ _ _ _) (norm_nonneg _) (by norm_num)
  · push_cast
    rw [← mul_assoc _ (2*1)]
    apply mul_le_mul_of_nonneg_right _ he
    linarith

omit [DecidableEq ι] in
lemma nest_adjoint {H A : Op ι} (hh : Hᴴ = H) (ha : Aᴴ = A) (k : ℕ) :
    (nest H (2*k) A)ᴴ = nest H (2*k) A ∧
    (nest H (2*k+1) A)ᴴ = -nest H (2*k+1) A := by
  have hb (n : ℕ) (h : (nest H n A)ᴴ = nest H n A) :
      (nest H (n+1) A)ᴴ = -nest H (n+1) A := by
    simp [nest_succ,comm,hh,h]
  suffices h : (nest H (2*k) A)ᴴ = nest H (2*k) A from ⟨h,hb _ h⟩
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2 = 2*k+1+1 from rfl,nest_succ,comm,
      Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      hb _ ih,hh]
    simp [sub_eq_neg_add,add_comm]

lemma rowHam_star (μ : ℝ) (a : Cuts L) (t : Bool) : (rowHam μ a t)ᴴ = rowHam μ a t := by
  simp only [rowHam,Matrix.conjTranspose_sum,gate_herm]

omit [DecidableEq ι] in
lemma odd_obs (ρ : Ensemble ι) {A B : Op ι} (ha : Aᴴ = A) (hb : Bᴴ = -B) :
    ρ.obs (comm A B) = -2 * ρ.obs (B * A) := by
  have he : ρ.obs (B*A) = -ρ.obs (A*B) := by
    have hh := congrArg Complex.re (ρ.adj (B*A))
    rw [Matrix.conjTranspose_mul,ha,hb,Matrix.mul_neg,map_neg,Complex.neg_re,Complex.conj_re] at hh
    exact hh.symm
  rw [comm,map_sub,he]
  ring

end Thermal
