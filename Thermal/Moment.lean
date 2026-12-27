module

public import Thermal.Words
public import Thermal.Gibbs

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma gap_entry (E : ι → ℝ) (A : Op ι) (i j : ι) :
    comm (energy E) A i j = ((E i - E j : ℝ) : ℂ) * A i j := by
  rw [comm,Matrix.sub_apply,energy,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Complex.ofReal_sub,sub_mul,mul_comm (A i j)]

lemma herm_vel (E : ι → ℝ) (A : Op ι) (h : A.IsHermitian) :
    (Complex.I • comm (energy E) A).IsHermitian := by
  change _ᴴ = _
  ext i j
  rw [Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.smul_apply,gap_entry,gap_entry,
    smul_eq_mul, smul_eq_mul,star_mul,star_mul,← Matrix.conjTranspose_apply,h.eq]
  simp
  ring

lemma velocity_sq (E : ι → ℝ) (A : Op ι) (i j : ι) :
    ‖(Complex.I • comm (energy E) A) i j‖^2 = (E i - E j)^2 * ‖A i j‖^2 := by
  rw [Matrix.smul_apply, norm_smul,Complex.norm_I, one_mul,gap_entry,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

lemma transfer (β : ℝ) (E : ι → ℝ) (A : Op ι) (f : ℝ → ℝ) :
    raw β E (Complex.I • comm (energy E) A) f =
      raw β E A (fun x => x^2 * f x) := by
  unfold raw
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [velocity_sq]
  unfold coeff
  split <;> ring

lemma double_diag (E : ι → ℝ) (A : Op ι) (h : A.IsHermitian) (j : ι) :
    (comm A (comm (energy E) A) j j).re = 2 * ∑ i, (E i-E j) * ‖A i j‖^2 := by
  rw [comm,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib,
    Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : A j i = conj (A i j) := by
    rw [← Complex.star_def,← Matrix.conjTranspose_apply,h.eq]
  rw [gap_entry,gap_entry,ha]
  have eq : conj (A i j) * ((↑(E i-E j) : ℂ) * A i j) -
      (↑(E j-E i) : ℂ) * conj (A i j) * A i j =
      2 * ((↑(E i-E j) : ℂ) * (A i j * conj (A i j))) := by
    push_cast
    ring
  rw [eq, Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [-Complex.ofReal_pow]

omit [DecidableEq ι] in
lemma weighted_swap (f g : ι → ι → ℝ) (h : ∀ i j, f i j + f j i = g i j + g j i) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := by
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h i j))
  simp only [Finset.sum_add_distrib] at eq
  rw [Finset.sum_comm (f := fun i j => f j i),Finset.sum_comm (f := fun i j => g j i)] at eq
  linarith

lemma square_coeff (β a b : ℝ) :
    coeff β (fun x => x^2) a b + coeff β (fun x => x^2) b a =
    Real.pi * (Real.exp (-β*a)*(b-a) + Real.exp (-β*b)*(a-b)) := by
  rcases lt_trichotomy a b with hl | rfl | hl
  · simp only [coeff,ite_eq_left hl,ite_eq_right hl.not_gt,add_zero]
    field_simp [(sub_pos.mpr hl).ne']
    ring
  · simp [coeff]
  · simp only [coeff,ite_eq_left hl,ite_eq_right hl.not_gt,zero_add]
    field_simp [(sub_pos.mpr hl).ne']
    ring

lemma raw_second (β : ℝ) (E : ι → ℝ) (A : Op ι) (h : A.IsHermitian) :
    raw β E A (fun x => x^2) =
      Real.pi / 2 * ∑ j, Real.exp (-β*E j) * (comm A (comm (energy E) A) j j).re := by
  simp only [raw,double_diag E A h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply weighted_swap
  intro i j
  have ha : ‖A i j‖ = ‖A j i‖ := by
    calc ‖A i j‖
      _ = ‖Aᴴ i j‖ := by rw [h.eq]
      _ = _ := by simp
  rw [ha, ← add_mul,square_coeff]
  ring

/-- Positive-side f-sum rule in a finite Gibbs trace, including arbitrary degeneracy. -/
lemma raw_contact (β : ℝ) (E : ι → ℝ) (A : Op ι) (h : A.IsHermitian) :
    raw β E (Complex.I • comm (energy E) A) 1 =
      Real.pi / 2 * ∑ j, Real.exp (-β*E j) * (comm A (comm (energy E) A) j j).re := by
  rw [transfer]
  simpa only [Pi.one_apply,mul_one] using raw_second β E A h

lemma raw_le (β : ℝ) (E : ι → ℝ) (A : Op ι) (C : ℝ) (h : ‖A‖ ≤ C) :
    Real.pi / 2 * ∑ j, Real.exp (-β*E j) * (A j j).re ≤ Real.pi / 2 * C * Z β E := by
  rw [mul_assoc, Z, Finset.mul_sum _ _ C]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    ((entry_norm A j j).trans h)) (Real.exp_pos _).le

end Thermal
