module

public import Thermal.Trace

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {β : ℝ}

lemma spike_integrable (f : ℝ → ℝ) (x w : ℝ) :
    Integrable f (spike x w : Measure ℝ) := by
  rw [spike,FiniteMeasure.toMeasure_smul]
  exact Integrable.smul_measure_nnreal (integrable_dirac (by finiteness))

lemma spike_integral (f : ℝ → ℝ) (x : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ∫ y, f y ∂(spike x w : Measure ℝ) = w * f x := by
  rw [spike,FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]
  change (w.toNNReal:ℝ) * (∫ y, f y ∂Measure.dirac x) = _
  rw [Real.coe_toNNReal _ hw,integral_dirac]

omit [Nonempty ι] in
lemma Table.integrable (A : Table ι) (β : ℝ) (f : ℝ → ℝ) :
    Integrable f (A.light β : Measure ℝ) := by
  rw [light,FiniteMeasure.toMeasure_smul]
  apply Integrable.smul_measure_nnreal
  simp only [lines,FiniteMeasure.toMeasure_sum,integrable_finsetSum_measure]
  exact fun i _ j _ => spike_integrable _ _ _

lemma Table.integral (A : Table ι) (hb : 0 < β) (f : ℝ → ℝ) :
    ∫ x, f x ∂(A.light β : Measure ℝ) = A.opt β f := by
  rw [light,FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,lines,
    FiniteMeasure.toMeasure_sum,integral_finsetSum_measure]
  · rw [opt,response,div_eq_inv_mul]
    change (((Z β A.E)⁻¹).toNNReal:ℝ) * _ = _
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (Z_pos _ _).le)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FiniteMeasure.toMeasure_sum,integral_finsetSum_measure (fun _ _ => spike_integrable _ _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [spike_integral _ _ (mul_nonneg (coeff_nonneg hb (f := 1) (fun _ => zero_le_one) _ _) (sq_nonneg _))]
    unfold coeff
    split <;> simp
    ring
  · intro i _
    rw [FiniteMeasure.toMeasure_sum,integrable_finsetSum_measure]
    exact fun _ _ => spike_integrable _ _ _

lemma Table.nonneg (A : Table ι) (hb : 0 < β) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ A.opt β f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (coeff_nonneg hb hf _ _) (sq_nonneg _)) (Z_pos _ _).le

lemma Table.mono (A : Table ι) (hb : 0 < β) {f g : ℝ → ℝ}
    (h : ∀ i j, A.E j < A.E i → f (A.E i-A.E j) ≤ g (A.E i-A.E j)) :
    A.opt β f ≤ A.opt β g := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (Z_pos _ _).le
  have hc := coeff_nonneg hb (f := 1) (fun _ => zero_le_one) (A.E j) (A.E i)
  by_cases he : A.E j < A.E i
  · simp only [coeff,ite_eq_left he,Pi.one_apply,mul_one] at hc
    simp only [coeff,ite_eq_left he]
    exact mul_le_mul_of_nonneg_left (h i j he) hc
  · simp [coeff,he]

omit [Nonempty ι] in
lemma Table.mult (A : Table ι) (β c : ℝ) (f : ℝ → ℝ) :
    A.opt β (fun x => c * f x) = c * A.opt β f := by
  unfold opt response raw
  rw [← mul_div_assoc]
  simp only [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold coeff
  split <;> ring

end Thermal
