module

public import Thermal.Vac

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
lemma trace_sq_zero (A : Op ι) (h : (Aᴴ * A).trace = 0) : A = 0 := by
  rw [tr_sq,Complex.ofReal_eq_zero] at h
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)).mp h
  ext i j
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (he j
    (Finset.mem_univ _)) i (Finset.mem_univ _)
  simpa using ha

lemma select_sqA (i : ι) (A : Op ι) : select i * A * select i = A i i • select i := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [select,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply,hj,hk]; grind

namespace Line
variable {P Q : Op ι} (p : Line P)
include p
omit [DecidableEq ι] in
lemma ne : P ≠ 0 := by
  intro h
  have ht := p.tr
  rw [h,Matrix.trace_zero] at ht
  exact zero_ne_one ht

lemma pick : ∃ i : ι, (modes P).2ᴴ * P * (modes P).2 = select i := by
  have hf := frame_modes (show P.IsHermitian from p.herm)
  let E := (modes P).1
  have he : energy E * energy E = energy E := by
    rw [show energy E = _ from hf.diag.symm,← conjugate_mul _ hf.right,p.sq]
  have hh (i : ι) : (E i:ℂ) = if E i = 1 then 1 else 0 := by
    have ht := congrArg (fun A : Op ι => A i i) he
    simp only [energy,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq] at ht
    have h := mul_eq_zero.mp (show (E i:ℂ) * ((E i:ℂ)-1) = 0 by rw [mul_sub,ht,mul_one,sub_self])
    rcases h with h|h
    · simp [Complex.ofReal_eq_zero.mp h]
    · simp [Complex.ofReal_eq_one.mp (sub_eq_zero.mp h)]
  have ht : (energy E).trace = 1 := by
    rw [show energy E = _ from hf.diag.symm,Matrix.trace_mul_cycle,hf.right,Matrix.one_mul,p.tr]
  simp only [energy,Matrix.trace_diagonal,hh] at ht
  have hcard : (Finset.univ.filter fun i => E i = 1).card = 1 := by
    simpa using ht
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i,?_⟩
  rw [hf.diag]
  apply congrArg Matrix.diagonal
  funext j
  have hx : E j = 1 ↔ j = i := by
    simpa using Iff.of_eq (congrArg (fun s : Finset ι => j ∈ s) hi)
  exact (hh j).trans (by simp only [hx])

def state (p : Line P) : Ensemble ι := ⟨P,by rw [p.herm,p.sq,p.tr]⟩
omit [DecidableEq ι] in
lemma ev (A : Op ι) : p.state.ev A = (P * A).trace := by
  rw [Ensemble.ev_eq]
  simp only [state,p.herm]
  rw [Matrix.trace_mul_cycle,p.sq]
lemma sandwich (A : Op ι) : P * A * P = (P * A).trace • P := by
  let U := (modes P).2
  have hf := frame_modes (show P.IsHermitian from p.herm)
  have hU : U * Uᴴ = 1 := hf.right
  obtain ⟨i,hi⟩ := p.pick
  change Uᴴ * P * U = select i at hi
  have ht : (P * A).trace = (Uᴴ * A * U) i i := by
    rw [← trace_select i (Uᴴ * A * U),← hi,← conjugate_mul _ hU,Matrix.trace_mul_cycle,hU,Matrix.one_mul]
  have he : Uᴴ * (P * A * P) * U = Uᴴ * ((P * A).trace • P) * U := by
    rw [conjugate_mul U hU,conjugate_mul U hU,Matrix.mul_smul,Matrix.smul_mul,hi,
      select_sqA,ht]
  have hj := congrArg (fun B => U * B * Uᴴ) he
  simpa only [← Matrix.mul_assoc,hU,Matrix.one_mul,Matrix.mul_assoc _ U Uᴴ,
    Matrix.mul_one] using hj

lemma eigen_on {A : Op ι} (h : A * P = P * A) : A * P = (P * A).trace • P := by
  rw [← p.sandwich,Matrix.mul_assoc,h,← Matrix.mul_assoc,p.sq]
end Line

end Thermal
