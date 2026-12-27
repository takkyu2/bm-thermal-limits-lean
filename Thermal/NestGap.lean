module

public import Thermal.ColdAvg
public import Thermal.Moment

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma nest_gap (E : ι → ℝ) (A : Op ι) (n : ℕ) (i j : ι) :
    nest (energy E) n A i j = ((↑(E i - E j):ℂ)^n) * A i j := by
  induction n with
  | zero => simp [nest]
  | succ n ih => rw [nest_succ,gap_entry,ih,pow_succ',mul_assoc]

lemma odd_gap (x y : ℝ) (k : ℕ) : (x-y)^(2*k+1) = -((y-x)^(2*k+1)) := by
  rw [← neg_sub y x,Odd.neg_pow (odd_two_mul_add_one _)]

lemma nest_diag (E : ι → ℝ) (A : Op ι) (h : A.IsHermitian) (k : ℕ) (j : ι) :
    (comm A (nest (energy E) (2*k+1) A) j j).re =
    2 * ∑ i, (E i-E j)^(2*k+1) * ‖A i j‖^2 := by
  rw [comm,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib,
    Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : A j i = conj (A i j) := by
    rw [← Complex.star_def,← Matrix.conjTranspose_apply,h.eq]
  rw [nest_gap,nest_gap,ha,← Complex.ofReal_pow,← Complex.ofReal_pow,odd_gap (E j),
    Complex.ofReal_neg]
  let z := ((E i - E j)^(2*k+1) : ℝ)
  have eq : conj (A i j) * ((z:ℂ) * A i j) - (-(z:ℂ)) * conj (A i j) * A i j =
      2 * ((z:ℂ) * (A i j * conj (A i j))) := by ring
  rw [eq,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [-Complex.ofReal_pow,z]

lemma pow_coeff (β a b : ℝ) (k : ℕ) :
    coeff β (fun x => x^2 * x^(2*k)) a b + coeff β (fun x => x^2 * x^(2*k)) b a =
    Real.pi * (Real.exp (-β*a)*(b-a)^(2*k+1) + Real.exp (-β*b)*(a-b)^(2*k+1)) := by
  rcases lt_trichotomy a b with hl | rfl | hl
  · simp only [coeff,ite_eq_left hl,ite_eq_right hl.not_gt,add_zero]
    rw [odd_gap a,pow_succ]
    field_simp [(sub_pos.mpr hl).ne']
    ring
  · simp [coeff]
  · simp only [coeff,ite_eq_left hl,ite_eq_right hl.not_gt,zero_add]
    rw [odd_gap b,pow_succ]
    field_simp [(sub_pos.mpr hl).ne']
    ring

lemma raw_nest (β : ℝ) (E : ι → ℝ) (A : Op ι) (h : A.IsHermitian) (k : ℕ) :
    raw β E (Complex.I • comm (energy E) A) (fun x => x^(2*k)) =
      Real.pi / 2 * ∑ j, Real.exp (-β*E j) * (comm A (nest (energy E) (2*k+1) A) j j).re := by
  rw [transfer]
  simp only [raw,nest_diag E A h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply weighted_swap
  intro i j
  have ha : ‖A i j‖ = ‖A j i‖ := by
    calc ‖A i j‖
      _ = ‖Aᴴ i j‖ := by rw [h.eq]
      _ = _ := by simp
  rw [ha, ← add_mul,pow_coeff]
  ring

lemma rotate_nest (H A U : Op ι) (h : U * Uᴴ = 1) (n : ℕ) :
    Uᴴ * nest H n A * U = nest (Uᴴ * H * U) n (Uᴴ * A * U) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nest_succ,nest_succ,conjugate_comm U h,ih]

lemma normal_nest (H A : Op ι) (x y : ℂ) (n : ℕ) :
    comm (x • (1:Op ι) + y • A) (nest H (n+1) (x • (1:Op ι) + y • A)) =
      (y*y) • comm A (nest H (n+1) A) := by
  have h : nest H (n+1) (x • (1:Op ι) + y • A) = y • nest H (n+1) A := by
    induction n with
    | zero =>
      simp [nest,comm,Matrix.mul_add,Matrix.add_mul,smul_sub]
    | succ n ih => rw [nest_succ,ih,commScalar]; rfl
  rw [h,commScalar,comm,comm]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,add_sub_add_left_eq_sub,← smul_sub,smul_smul]

lemma raw_modes {H : Op ι} (h : H.IsHermitian) {P : Op ι} (hp : P.IsHermitian) (β : ℝ)
    (k : ℕ) :
    raw β (table H P).E (table H P).current (fun x => x^(2*k)) =
      Real.pi / 2 * ∑ j, Real.exp (-β*(table H P).E j) *
        (eigen h j).obs (comm P (nest H (2*k+1) P)) := by
  let U := (modes H).2
  have hh := frame_modes h
  have ha : (table H P).P.IsHermitian := by
    show (Uᴴ * P * U)ᴴ = Uᴴ * P * U
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hp.eq,Matrix.mul_assoc]
  rw [Table.current,raw_nest _ _ _ ha]
  simp only [eigen,Ensemble.obs_eq,ket_ev,conjugate_comm _ hh.right,rotate_nest _ _ _ hh.right,hh.diag]
  rfl

end Thermal
