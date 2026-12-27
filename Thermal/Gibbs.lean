module

public import Thermal.Spectral

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
lemma entry_norm (A : Matrix ι κ ℂ) (i : ι) (j : κ) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ κ := PiLp.single 2 j 1
  have h := (PiLp.norm_apply_le _ i).trans (Matrix.l2_opNorm_mulVec A v)
  have hv : v.ofLp = Pi.single j 1 := rfl
  have hn : ‖v‖ = 1 := by simp [v]
  rw [hv,Matrix.mulVec_single_one,hn,mul_one] at h
  exact h

lemma unit_norm [Nonempty ι] {U : Op ι} (h : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have hd := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [h, norm_one] at hd
  nlinarith [norm_nonneg U]

lemma rotate_bound [Nonempty ι] {U : Op ι} (h : Uᴴ * U = 1) (A : Op ι) :
    ‖U * A * Uᴴ‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖U‖ * ‖A‖ * ‖Uᴴ‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose,unit_norm h, one_mul, mul_one]

omit [DecidableEq κ] [Fintype ι] in
lemma row_sq {U : Matrix ι κ ℂ} (h : U * Uᴴ = 1) (i : ι) : ∑ j, ‖U i j‖^2 = 1 := by
  have hi := congrArg (fun A => A i i) h
  apply Complex.ofReal_injective
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Matrix.one_apply_eq, Complex.ofReal_sum,
    Complex.ofReal_one] using hi

omit [DecidableEq ι] [Fintype κ] in
lemma col_sq {U : Matrix ι κ ℂ} (h : Uᴴ * U = 1) (j : κ) : ∑ i, ‖U i j‖^2 = 1 := by
  have hr := row_sq (U := Uᴴ) (by rwa [Matrix.conjTranspose_conjTranspose]) j
  simpa using hr

omit [DecidableEq ι] [Fintype ι] in
lemma diag_mix (U : Matrix ι κ ℂ) (D : κ → ℝ) (i : ι) :
    (U * energy D * Uᴴ) i i = ((∑ j, ‖U i j‖^2 * D j : ℝ) : ℂ) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [energy,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def,
    mul_right_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

/-- Partition functions of arbitrary (possibly noncommuting) Hamiltonians.
The rectangular overlap also allows a different indexing of the same space. -/
theorem gibbs_compare (β C : ℝ) (hβ : 0 < β)
    (E : ι → ℝ) (D : κ → ℝ) (U : Matrix ι κ ℂ) (h₁ : Uᴴ * U = 1) (h₂ : U * Uᴴ = 1)
    (h : ‖energy E - U * energy D * Uᴴ‖ ≤ C) :
    Z β E ≤ Real.exp (β*C) * Z β D := by
  have hr (i : ι) : ∑ j, ‖U i j‖^2 * D j ≤ E i + C := by
    have ha := (entry_norm _ i i).trans h
    rw [Matrix.sub_apply,diag_mix,energy,Matrix.diagonal_apply_eq,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] at ha
    linarith [(abs_le.mp ha).1]
  calc
    Z β E ≤ ∑ i, Real.exp (β*C) * (∑ j, ‖U i j‖^2 * Real.exp (-β*D j)) := by
      apply Finset.sum_le_sum
      intro i _
      have hj := convexOn_exp.map_sum_le (w := fun j => ‖U i j‖^2)
        (p := fun j => -β*D j) (fun j _ => sq_nonneg _) (row_sq h₂ i) (fun _ _ => mem_univ _)
      simp only [smul_eq_mul] at hj
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      simp_rw [mul_left_comm (‖_‖^2) (-β), ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (hr i) hβ.le]
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [← Finset.sum_mul, col_sq h₁,one_mul,Z]

end Thermal
