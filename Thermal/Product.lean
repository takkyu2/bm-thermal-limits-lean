module

public import Thermal.Spectral

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma Z_plus (β : ℝ) (E : ι → ℝ) (D : κ → ℝ) :
    Z β (plusE E D) = Z β E * Z β D := by
  simp only [Z, Fintype.sum_prod_type, plusE, mul_add, Real.exp_add, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

lemma coeff_shift (β : ℝ) (f : ℝ → ℝ) (a b c : ℝ) :
    coeff β f (a+c) (b+c) = coeff β f a b * Real.exp (-β*c) := by
  simp only [coeff,add_lt_add_iff_right,add_sub_add_right_eq_sub,mul_add,Real.exp_add]
  split <;> ring

variable [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
lemma raw_pair (β : ℝ) (E : ι → ℝ) (D : κ → ℝ) (J : Op ι) (B : Op κ)
    (f : ℝ → ℝ) (i j : ι) (k l : κ) :
    coeff β f (plusE E D (j,l)) (plusE E D (i,k)) * ‖plusJ J B (i,k) (j,l)‖^2 =
      (if k = l then coeff β f (E j) (E i) * ‖J i j‖^2 * Real.exp (-β*D k) else 0) +
      (if i = j then coeff β f (D l) (D k) * ‖B k l‖^2 * Real.exp (-β*E i) else 0) := by
  simp only [plusE,plusJ,Matrix.of_apply]
  by_cases hi : i = j
  · subst j
    by_cases hk : k = l
    · subst l
      simp [coeff]
    · simp only [ite_eq_right hk, ite_true, zero_add, add_comm (E i), coeff_shift]
      ring
  · by_cases hk : k = l
    · subst l
      simp only [ite_true, ite_eq_right hi, add_zero, coeff_shift]
      ring
    · simp [hi,hk]

lemma raw_plus (β : ℝ) (E : ι → ℝ) (D : κ → ℝ) (J : Op ι) (B : Op κ) (f : ℝ → ℝ) :
    raw β (plusE E D) (plusJ J B) f = raw β E J f * Z β D + raw β D B f * Z β E := by
  rw [raw]
  simp only [Fintype.sum_prod_type, raw_pair, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [raw, Z, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_mul, Finset.mul_sum]
  · simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [raw, Z, Finset.mul_sum]
    simp only [Finset.sum_mul]

/-- Additivity holds for every real test, including the indicator of a single line. -/
theorem tensor_response [Nonempty ι] [Nonempty κ]
    (β : ℝ) (E : ι → ℝ) (D : κ → ℝ) (J : Op ι) (B : Op κ) (f : ℝ → ℝ) :
    response β (plusE E D) (plusJ J B) f = response β E J f + response β D B f := by
  have he := (Z_pos β E).ne'
  have hd := (Z_pos β D).ne'
  unfold response
  rw [raw_plus, Z_plus]
  field_simp

omit [DecidableEq ι] in
lemma response_zero (β : ℝ) (E : ι → ℝ) (f : ℝ → ℝ) : response β E 0 f = 0 := by
  simp [response,raw]

end Thermal
