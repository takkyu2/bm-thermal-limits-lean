module

public import Thermal.Statement

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {S ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {P : Probe S ι}

namespace Words

lemma zero (W : Words S ι m P) : energy P.E = ∑ u, W.H u := by
  simpa [P.origin] using W.phase 0

lemma exp_slope (d t : ℝ) : HasDerivAt (fun s : ℝ =>
    Complex.exp (-Complex.I * (s : ℂ) * d))
    (Complex.exp (-Complex.I * (t : ℂ) * d) * (-Complex.I * d)) t := by
  simpa using ((((hasDerivAt_id' t).ofReal_comp).const_mul (-Complex.I)).mul_const (d : ℂ)).cexp

def slope (W : Words S ι m P) (t : ℝ) (i j : ι) :=
  ∑ u, Complex.exp (-Complex.I * (t : ℂ) * W.d u) * (-Complex.I * W.d u) * W.H u i j

lemma first (W : Words S ι m P) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ => P.K (s • (1 : S → ℝ)) i j) (W.slope t i j) t := by
  simp only [W.phase, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, slope]
  exact HasDerivAt.fun_sum fun u _ => (exp_slope (W.d u) t).mul_const _

lemma comm_sum (W : Words S ι m P) :
    comm (energy P.E) W.X = ∑ u, W.d u • W.H u := by
  rw [W.zero,comm,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ => W.shift u

lemma velocity (W : Words S ι m P) :
    P.J 1 = Complex.I • comm (energy P.E) W.X := by
  ext i j
  have h := (P.deriv 1 i j).unique (W.first 0 i j)
  rw [W.comm_sum]
  apply neg_injective
  rw [h]
  simp only [slope, Complex.ofReal_zero, mul_zero,zero_mul,Complex.exp_zero,one_mul,
    Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib, neg_mul,mul_assoc]

lemma contact (W : Words S ι m P) :
    comm W.X (comm (energy P.E) W.X) = ∑ u, (-(W.d u)^2) • W.H u := by
  rw [W.comm_sum,comm,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← neg_sub, ← comm, W.shift,
    smul_neg,smul_smul,← sq,neg_smul]

lemma second (W : Words S ι m P) (i j : ι) :
    HasDerivAt (fun s => W.slope s i j) (comm W.X (comm (energy P.E) W.X) i j) (0 : ℝ) := by
  rw [W.contact, Matrix.sum_apply]
  unfold slope
  apply HasDerivAt.fun_sum
  intro u _
  have h := ((exp_slope (W.d u) 0).mul_const (-Complex.I * W.d u)).mul_const (W.H u i j)
  convert h using 1
  simp only [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
  ring_nf
  simp [Complex.I_sq]
end Words

end Thermal
