module

public import Thermal.Statement

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma Z_pos [Nonempty ι] (β : ℝ) (E : ι → ℝ) : 0 < Z β E :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma coeff_nonneg {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (a b : ℝ) :
    0 ≤ coeff β f a b := by
  unfold coeff
  split_ifs with h
  · have : 0 < Real.exp (-β*a) - Real.exp (-β*b) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (by linarith)))
    have : 0 < b-a := sub_pos.mpr h
    specialize hf (b-a)
    positivity
  · exact le_rfl

lemma raw_nonneg {β : ℝ} (hβ : 0 < β) (E : ι → ℝ) (J : Op ι)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ raw β E J f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (coeff_nonneg hβ hf _ _) (sq_nonneg _)

lemma response_nonneg [Nonempty ι] {β : ℝ} (hβ : 0 < β) (E : ι → ℝ) (J : Op ι)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ response β E J f :=
  div_nonneg (raw_nonneg hβ E J hf) (Z_pos β E).le

lemma point_nonneg (x y : ℝ) : 0 ≤ point x y := by
  unfold point
  split <;> norm_num

section
variable [DecidableEq ι] [DecidableEq κ]
  {E : ι → ℝ} {D : κ → ℝ} {U : Matrix ι κ ℂ}

lemma Change.matching (h : Change E D U) (i : ι) (j : κ) (hu : U i j ≠ 0) :
    E i = D j := by
  have hi := congrArg (fun A => A i j) h.inter
  simp only [energy, Matrix.diagonal_mul, Matrix.mul_diagonal] at hi
  rw [mul_comm (U i j)] at hi
  exact Complex.ofReal_injective (mul_right_cancel₀ hu hi)

lemma Change.partition (h : Change E D U) (β : ℝ) : Z β E = Z β D := by
  let A := energy fun i => Real.exp (-β * E i)
  let B := energy fun j => Real.exp (-β * D j)
  have hab : A * U = U * B := by
    ext i j
    simp only [A,B,energy,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hi : U i j = 0
    · simp [hi]
    · rw [h.matching i j hi, mul_comm]
  have ht : A.trace = B.trace := by
    calc A.trace
      _ = (A * U * Uᴴ).trace := by rw [Matrix.mul_assoc, h.right, Matrix.mul_one]
      _ = (U * B * Uᴴ).trace := by rw [hab]
      _ = B.trace := by rw [Matrix.trace_mul_cycle, h.left, Matrix.one_mul]
  apply Complex.ofReal_injective
  simpa [Z,A,B,energy,Matrix.trace_diagonal] using ht

def mark (β : ℝ) (E : ι → ℝ) (J : Op ι) (f : ℝ → ℝ) : Op ι :=
  Matrix.of fun i j => (coeff β f (E j) (E i) : ℂ) * J i j

lemma Change.marked (h : Change E D U) (β : ℝ) (J : Op ι) (f : ℝ → ℝ) :
    mark β D (Uᴴ * J * U) f = Uᴴ * mark β E J f * U := by
  ext a b
  simp only [mark,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : U i a = 0
  · simp [hi]
  by_cases hj : U j b = 0
  · simp [hj]
  rw [h.matching i a hi, h.matching j b hj]
  ring

omit [DecidableEq ι] in
lemma trace_mark (β : ℝ) (E : ι → ℝ) (J : Op ι) (f : ℝ → ℝ) :
    (mark β E J f * Jᴴ).trace = (raw β E J f : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mark, Matrix.of_apply,
    Matrix.conjTranspose_apply, Complex.star_def, raw, Complex.ofReal_sum, Complex.ofReal_mul,
    mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma Change.raw_eq (h : Change E D U) (β : ℝ) (J : Op ι) (f : ℝ → ℝ) :
    raw β D (Uᴴ * J * U) f = raw β E J f := by
  apply Complex.ofReal_injective
  rw [← trace_mark, ← trace_mark, h.marked, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  let W := mark β E J f
  change (Uᴴ * W * U * (Uᴴ * (Jᴴ * U))).trace = (W * Jᴴ).trace
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (Uᴴ * W), h.right, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, h.right, Matrix.one_mul]

lemma Change.resp (h : Change E D U) (β : ℝ) (J : Op ι) (f : ℝ → ℝ) :
    response β D (Uᴴ * J * U) f = response β E J f := by
  rw [response, response, h.raw_eq, h.partition]
end

end Thermal
