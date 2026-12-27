module

public import Thermal.Ensemble
public import Thermal.Law

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def select (i : ι) : Op ι := Matrix.diagonal fun k => if k = i then 1 else 0

omit [Fintype ι] in
lemma select_star (i : ι) : (select i)ᴴ = select i := by
  ext x y
  by_cases h : x = y <;> simp [select,Matrix.conjTranspose_apply,h,eq_comm]

lemma select_sq (i : ι) : select i * select i = select i := by
  rw [select,Matrix.diagonal_mul_diagonal]
  simp

lemma trace_select (i : ι) (A : Op ι) : (select i * A).trace = A i i := by
  simp [Matrix.trace,select,Matrix.diagonal_mul]

def ket (U : Op ι) (h : Uᴴ * U = 1) (i : ι) : Ensemble ι where
  W := U * select i
  tr := by
    rw [Matrix.conjTranspose_mul,select_star,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,h,
      Matrix.one_mul,select_sq,select,Matrix.trace_diagonal]
    simp

lemma ket_ev (U : Op ι) (h : Uᴴ * U = 1) (i : ι) (A : Op ι) :
    (ket U h i).ev A = (Uᴴ * A * U) i i := by
  rw [Ensemble.ev_eq]
  dsimp only [ket]
  rw [Matrix.conjTranspose_mul,select_star,← Matrix.mul_assoc _ U (select i),
    Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,select_sq,
    Matrix.mul_assoc,Matrix.mul_assoc,trace_select,Matrix.mul_assoc]

def eigen {H : Op ι} (h : H.IsHermitian) (i : ι) : Ensemble ι :=
  ket (modes H).2 (frame_modes h).left i

lemma eigen_val {H : Op ι} (h : H.IsHermitian) (i : ι) :
    (eigen h i).obs H = (modes H).1 i := by
  rw [Ensemble.obs_eq,eigen,ket_ev,(frame_modes h).diag,energy,Matrix.diagonal_apply_eq,Complex.ofReal_re]

def Ensemble.inFrame (ρ : Ensemble ι) (U : Op ι) (h : U * Uᴴ = 1) : Ensemble ι where
  W := Uᴴ * ρ.W
  tr := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U,h,Matrix.one_mul,ρ.tr]

lemma Ensemble.rotate (ρ : Ensemble ι) (U : Op ι) (h : U * Uᴴ = 1) (A : Op ι) :
    (ρ.inFrame U h).ev (Uᴴ * A * U) = ρ.ev A := by
  simp only [ev_eq,inFrame,Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,h,Matrix.one_mul,← Matrix.mul_assoc U Uᴴ,h,Matrix.one_mul]

def Ensemble.law (ρ : Ensemble ι) : Law ι where
  w j := ∑ i, ‖ρ.W j i‖^2
  good _ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  total := by
    rw [Finset.sum_comm]
    exact Complex.ofReal_injective ((tr_sq ρ.W).symm.trans (ρ.tr.trans Complex.ofReal_one.symm))

lemma Ensemble.diag (ρ : Ensemble ι) (E : ι → ℝ) : ρ.obs (energy E) = ρ.law.avg E := by
  rw [obs_eq,ev_eq,Matrix.trace_mul_cycle]
  simp only [Matrix.trace,Matrix.diag_apply,energy,Matrix.mul_diagonal]
  simp only [Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum,← Complex.ofReal_mul, Complex.ofReal_re,law,Law.avg]

lemma Ensemble.energy_law (ρ : Ensemble ι) {H : Op ι} (h : H.IsHermitian) :
    ρ.obs H = (ρ.inFrame _ (frame_modes h).right).law.avg (modes H).1 := by
  rw [← Ensemble.diag, ← (frame_modes h).diag,obs_eq,obs_eq,rotate]

end Thermal
