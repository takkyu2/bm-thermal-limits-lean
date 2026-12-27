module

public import Thermal.SegmentBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma Y_opt {ι : Type} [Fintype ι] [DecidableEq ι] (β : ℝ) (Y : Table ι) (s : Set ℝ) :
    Y.opt β (s.indicator 1) = polarizationSum β Y s := by
  rw [Table.opt,response,Table.current,transfer,polarizationSum,div_mul_eq_mul_div,raw]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : Real.exp (-β*Y.E i) =
      Real.exp (-β*Y.E j) * Real.exp (-β*(Y.E i-Y.E j)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [coeff,he]
  by_cases h : Y.E j < Y.E i
  · rw [ite_eq_left h,ite_eq_left h]
    have hh := sub_ne_zero.mpr h.ne'
    field_simp
  simp [h]

set_option synthInstance.maxSize 20000 in
lemma polarization_identity (μ : ℝ) {β : ℝ} (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s =
      polarizationSum β (torusM μ (n+3)) s / ((n+3:ℕ):ℝ)^2 := by
  rw [opticalM]
  rw [mass_scale _ _ (by positivity),Table.light_mass _ hb,Y_opt,div_eq_inv_mul]

end Thermal
