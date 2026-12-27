module

public import Thermal.Inverse

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

/-- A normalized Hilbert-Schmidt amplitude. In a pure state it may be a
rank-one projection, or a matrix with a single normalized column. -/
structure Ensemble (ι : Type) [Fintype ι] where
  W : Op ι
  tr : (Wᴴ * W).trace = 1

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma tr_sq (A : Op ι) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A j i‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

omit [DecidableEq ι] in
lemma tr_inner (A B : Op ι) :
    ‖(Aᴴ * B).trace‖ ≤ Real.sqrt (Aᴴ * A).trace.re * Real.sqrt (Bᴴ * B).trace.re := by
  rw [tr_sq,tr_sq,Complex.ofReal_re,Complex.ofReal_re]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have he (i : ι) : ‖∑ j, star (A j i) * B j i‖ ≤
      Real.sqrt (∑ j, ‖A j i‖^2) * Real.sqrt (∑ j, ‖B j i‖^2) := by
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,norm_star]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans
    (Real.sum_sqrt_mul_sqrt_le _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))

namespace Ensemble
variable (ρ : Ensemble ι)

omit [DecidableEq ι] in
def ev : Op ι →ₗ[ℂ] ℂ where
  toFun A := (ρ.Wᴴ * A * ρ.W).trace
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  map_smul' c A := by rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]; rfl

def obs : Op ι →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (ρ.ev.restrictScalars ℝ)

omit [DecidableEq ι] in
lemma ev_eq (A : Op ι) : ρ.ev A = (ρ.Wᴴ * A * ρ.W).trace := rfl
omit [DecidableEq ι] in
lemma obs_eq (A : Op ι) : ρ.obs A = (ρ.ev A).re := rfl

@[simp] lemma ev_one : ρ.ev 1 = 1 := by rw [ev_eq,Matrix.mul_one,ρ.tr]
@[simp] lemma obs_one : ρ.obs 1 = 1 := by rw [obs_eq,ev_one,Complex.one_re]

omit [DecidableEq ι] in
lemma adj (A : Op ι) : ρ.ev Aᴴ = conj (ρ.ev A) := by
  rw [ev_eq,ev_eq,← Complex.star_def,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [DecidableEq ι] in
lemma sesq (A B : Op ι) :
    ρ.ev (Aᴴ * B) = ((A * ρ.W)ᴴ * (B * ρ.W)).trace := by
  rw [ev_eq,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
lemma normSq (A : Op ι) : ρ.obs (Aᴴ * A) = ∑ i, ∑ j, ‖(A * ρ.W) j i‖^2 := by
  rw [obs_eq,sesq,tr_sq,Complex.ofReal_re]

omit [DecidableEq ι] in
lemma positive (A : Op ι) : 0 ≤ ρ.obs (Aᴴ * A) := by
  rw [normSq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
lemma schwarz (A B : Op ι) : ‖ρ.ev (Aᴴ * B)‖ ≤
    Real.sqrt (ρ.obs (Aᴴ * A)) * Real.sqrt (ρ.obs (Bᴴ * B)) := by
  rw [obs_eq,obs_eq,sesq,sesq,sesq]
  exact tr_inner _ _

lemma obs_sq_bound (A : Op ι) : ρ.obs (Aᴴ * A) ≤ ‖A‖^2 := by
  have ht := congrArg Complex.re ρ.tr
  rw [tr_sq,Complex.ofReal_re,Complex.one_re] at ht
  rw [normSq]
  calc
    _ ≤ ∑ i, ‖A‖^2 * (∑ j, ‖ρ.W j i‖^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      let v : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm fun j => ρ.W j i
      have hv := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A v) 2
      rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq] at hv
      exact hv
    _ = _ := by rw [← Finset.mul_sum,ht,mul_one]

lemma right_bound (A B : Op ι) :
    ‖ρ.ev (A * B)‖ ≤ ‖A‖ * Real.sqrt (ρ.obs (Bᴴ * B)) := by
  have hh := ρ.schwarz Aᴴ B
  rw [Matrix.conjTranspose_conjTranspose] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hv := ρ.obs_sq_bound Aᴴ
  rw [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] at hv
  exact (Real.sqrt_le_sqrt hv).trans_eq (Real.sqrt_sq (norm_nonneg _))

lemma ev_bound (A : Op ι) : ‖ρ.ev A‖ ≤ ‖A‖ := by
  simpa using ρ.right_bound A 1

lemma obs_bound (A : Op ι) : |ρ.obs A| ≤ ‖A‖ :=
  (Complex.abs_re_le_norm _).trans (ρ.ev_bound A)
end Ensemble

end Thermal
