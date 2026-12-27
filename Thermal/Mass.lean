module

public import Thermal.Statement
public import Thermal.SumRule

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

lemma mass_real (μ : Spectrum) (s : Set ℝ) : mass μ s = (μ : Measure ℝ).real s := rfl

lemma coe_mass (μ : Spectrum) (s : Set ℝ) :
    ENNReal.ofReal (mass μ s) = (μ : Measure ℝ) s := by
  rw [mass, ENNReal.ofReal_coe_nnreal, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

lemma mass_zero_iff (μ : Spectrum) (s : Set ℝ) : mass μ s = 0 ↔ (μ : Measure ℝ) s = 0 := by
  rw [← coe_mass,mass,ENNReal.ofReal_coe_nnreal,ENNReal.coe_eq_zero,NNReal.coe_eq_zero]

lemma mass_nn (μ : Spectrum) (s : Set ℝ) : 0 ≤ mass μ s := NNReal.coe_nonneg _
lemma mass_mono (μ : Spectrum) {s t : Set ℝ} (h : s ⊆ t) : mass μ s ≤ mass μ t :=
  NNReal.coe_le_coe.mpr (μ.apply_mono h)

lemma mass_sum {α : Type} (f : α → Spectrum) (t : Finset α) (s : Set ℝ) :
    mass (∑ i ∈ t, f i) s = ∑ i ∈ t, mass (f i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mass]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [mass, FunLike.coe_add, Pi.add_apply, NNReal.coe_add]

lemma mass_scale (μ : Spectrum) (s : Set ℝ) {c : ℝ} (hc : 0 ≤ c) :
    mass (c.toNNReal • μ) s = c * mass μ s := by
  simp only [mass,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
    NNReal.coe_mul,Real.coe_toNNReal c hc]

lemma spike_val (s : Set ℝ) (x : ℝ) {w : ℝ} (h : 0 ≤ w) :
    mass (spike x w) s = w * s.indicator 1 x := by
  classical
  rw [spike,mass_scale _ _ h,mass_real,Measure.real_def]
  change w * (Measure.dirac x s).toReal = _
  rw [Measure.dirac_apply]
  by_cases hx : x ∈ s <;> simp [hx]

variable {ι S A : Type} [Fintype ι] {r : ℕ}

lemma lines_val (s : Set ℝ) {β : ℝ} (hβ : 0 < β) (E : ι → ℝ) (J : Op ι) :
    mass (lines β E J) s = raw β E J (s.indicator 1) := by
  simp only [lines,mass_sum,raw]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [spike_val _ _ (mul_nonneg (coeff_nonneg hβ (f := 1) (fun _ => zero_le_one) _ _) (sq_nonneg _))]
  unfold coeff
  split <;> simp
  ring

namespace LocalBox
variable [DecidableEq ι] [Nonempty ι] [Fintype S] [Fintype A] [DecidableEq S]
  [Nonempty S] [Nonempty A] (M : LocalBox A S ι r)

lemma spectrum_val (s : Set ℝ) {β : ℝ} (hβ : 0 < β) :
    mass (M.spectrum β) s = M.avg β (s.indicator 1) := by
  have ht := M.total_pos β
  rw [spectrum,mass_scale _ _ (by positivity),avg_raw,div_eq_inv_mul]
  simp only [mass_sum, lines_val s hβ]

lemma spectrum_atom (x : ℝ) {β : ℝ} (hβ : 0 < β) :
    mass (M.spectrum β) {x} = M.avg β (point x) := by
  rw [M.spectrum_val _ hβ]
  congr 1

lemma mass_bound {β : ℝ} (hβ : 0 < β) :
    mass (M.spectrum β) univ ≤ Real.pi / 2 * (r:ℝ)^4 := by
  rw [M.spectrum_val _ hβ,indicator_univ]
  exact (M.moments β).1

lemma tail {β : ℝ} (hβ : 0 < β) {R : ℝ} (hR : 0 < R) :
    mass (M.spectrum β) (Icc (-R) R)ᶜ ≤ Real.pi / 2 * (8*(r:ℝ)^8) / R^2 := by
  rw [le_div_iff₀ (by positivity),M.spectrum_val _ hβ]
  apply le_trans _ (M.moments β).2
  rw [avg_raw,avg_raw,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (M.total_pos β).le (by positivity))
  simp only [raw,Finset.sum_mul]
  refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_
  generalize ((M.block τ).E i) = b
  generalize ((M.block τ).E j) = a
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hc := coeff_nonneg hβ (f := 1) (fun _ => zero_le_one) a b
  unfold coeff at *
  split <;> rename_i h
  · simp only [ite_eq_left h, Pi.one_apply,mul_one] at hc
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    by_cases he : b-a ∈ Icc (-R) R
    · simp [he,sq_nonneg]
    · have hb : R < |b-a| := lt_of_not_ge (by simpa only [abs_le,mem_Icc] using he)
      simpa [he] using (sq_lt_sq.mpr (show |R| < |b-a| by rwa [abs_of_pos hR])).le
  · simp
end LocalBox

end Thermal
