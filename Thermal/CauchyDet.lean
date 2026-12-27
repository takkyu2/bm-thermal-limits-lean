module

public import Thermal.Entries

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {n : ℕ}

def kernelC (x y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (x i - y j)⁻¹

def lowerC (x y : Fin (n+1) → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
      if i ≠ 0 ∧ j = 0 then -(x 0-y 0) / (x i-y 0) else 0

lemma lower_det (x y : Fin (n+1) → ℂ) : (lowerC x y).det = 1 := by
  have ht : (lowerC x y).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [lowerC,h.ne,ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) h)]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  exact Finset.prod_eq_one fun i _ => by by_cases h : i = 0 <;> simp [lowerC,h]

lemma lower_eval (x y : Fin (n+1) → ℂ) (i j : Fin (n+1)) :
    (lowerC x y * kernelC x y) i j =
      (x i - y j)⁻¹ + if i = 0 then 0 else -(x 0-y 0) / (x i-y 0) * (x 0-y j)⁻¹ := by
  by_cases hi : i = 0 <;>
    simp [Matrix.mul_apply,lowerC,kernelC,Finset.sum_add_distrib,add_mul,hi,ite_mul]

def tailVec {α : Type} (x : Fin (n+1) → α) : Fin n → α := fun i => x i.succ

lemma cauchy_step (x y : Fin (n+1) → ℂ) (h : ∀ i j, x i ≠ y j) :
    (kernelC x y).det = (x 0-y 0)⁻¹ *
     ((∏ i : Fin n, (x i.succ-x 0) / (x i.succ-y 0)) *
       ((∏ j : Fin n, (y 0-y j.succ) / (x 0-y j.succ)) * (kernelC (tailVec x) (tailVec y)).det)) := by
  let B := lowerC x y * kernelC x y
  have he (i : Fin n) : B i.succ 0 = 0 := by
    unfold B
    rw [lower_eval,ite_eq_right (Fin.succ_ne_zero i)]
    have h1 := sub_ne_zero.mpr (h 0 0)
    have h2 := sub_ne_zero.mpr (h i.succ 0)
    field_simp
    ring
  have hf : B.submatrix Fin.succ Fin.succ = Matrix.of fun i j =>
      ((x i.succ-x 0) / (x i.succ-y 0)) *
        (Matrix.of fun (k l : Fin n) =>
          (y 0-y l.succ) / (x 0-y l.succ) * kernelC (tailVec x) (tailVec y) k l) i j := by
    ext i j
    rw [Matrix.submatrix_apply]
    unfold B
    rw [lower_eval,ite_eq_right (Fin.succ_ne_zero i)]
    simp only [Matrix.of_apply,kernelC,tailVec]
    have h1 := sub_ne_zero.mpr (h i.succ j.succ)
    have h2 := sub_ne_zero.mpr (h i.succ 0)
    have h3 := sub_ne_zero.mpr (h 0 j.succ)
    field_simp
    ring
  calc
    _ = B.det := by rw [show B = lowerC x y * kernelC x y from rfl,Matrix.det_mul,lower_det,one_mul]
    _ = _ := by
      rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ,Fin.succAbove_zero,hf,
        Matrix.det_mul_column,Matrix.det_mul_row]
      have hz : B 0 0 = (x 0 - y 0)⁻¹ := by simp [B,lower_eval]
      simp [hz,he]

def intra (x : Fin n → ℂ) := ∏ i, ∏ j, if i = j then 1 else ‖x i - x j‖
def across (x y : Fin n → ℂ) := ∏ i, ∏ j, ‖x i-y j‖

lemma intra_step (x : Fin (n+1) → ℂ) :
    intra x = (∏ i : Fin n, ‖x i.succ-x 0‖)^2 * intra (tailVec x) := by
  rw [intra,Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ,ite_true,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),
    ite_false,one_mul,Finset.prod_mul_distrib,Fin.succ_inj,intra,tailVec]
  rw [pow_two,mul_assoc]
  simp only [norm_sub_rev (x 0)]

lemma across_step (x y : Fin (n+1) → ℂ) :
    across x y = ‖x 0-y 0‖ * (∏ i : Fin n, ‖x 0-y i.succ‖) *
      ((∏ i : Fin n, ‖x i.succ-y 0‖) * across (tailVec x) (tailVec y)) := by
  rw [across,Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ,Finset.prod_mul_distrib,across,tailVec]

lemma cauchy_sq (x y : Fin n → ℂ) (h : ∀ i j, x i ≠ y j) :
    ‖(kernelC x y).det‖^2 = intra x * intra y / (across x y)^2 := by
  induction n with
  | zero => simp [Matrix.det_fin_zero,intra,across]
  | succ n ih =>
    rw [cauchy_step x y h,intra_step,intra_step,across_step]
    simp only [norm_mul,norm_inv,norm_prod,norm_div,Finset.prod_div_distrib,mul_pow,
      ih (tailVec x) (tailVec y) (fun i j => h i.succ j.succ),norm_sub_rev (y 0)]
    simp only [div_eq_mul_inv,mul_inv,inv_pow]
    ring

end Thermal
