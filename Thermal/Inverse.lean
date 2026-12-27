module

public import Thermal.FiniteOpt
public import Thermal.Frame

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {β l : ℝ}

def invTwo (x : ℝ) := (x^2)⁻¹
lemma invTwo_nn (x : ℝ) : 0 ≤ invTwo x := inv_nonneg.mpr (sq_nonneg _)

lemma inv_coeff (hb : 0 < β) (a b : ℝ) :
    coeff β (fun x => x^2 * invTwo x) a b ≤ Real.pi * β * Real.exp (-β*a) := by
  by_cases h : a < b
  · have he : Real.exp (-β*b) = Real.exp (-β*a) * Real.exp (-β*(b-a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-β*(b-a)))
      (Real.exp_pos (-β*a)).le
    rw [coeff,ite_eq_left h,invTwo,mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr h.ne')),
      mul_one,div_le_iff₀ (sub_pos.mpr h),he]
    calc
      _ ≤ Real.pi * (Real.exp (-β*a) - Real.exp (-β*a) * (-β*(b-a)+1)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) Real.pi_pos.le
      _ = _ := by ring
  · rw [coeff,ite_eq_right h]
    positivity

omit [Nonempty ι] in
lemma col_bound (P : Op ι) (j : ι) : ∑ i, ‖P i j‖^2 ≤ ‖P‖^2 := by
  let v : EuclideanSpace ℂ ι := PiLp.single 2 j 1
  have hv : v.ofLp = Pi.single j 1 := rfl
  have hn : ‖v‖ = 1 := by simp [v]
  have h := Matrix.l2_opNorm_mulVec P v
  rw [hv,Matrix.mulVec_single_one,hn,mul_one] at h
  exact (EuclideanSpace.norm_sq_eq _).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) h 2)

lemma Table.inv_moment (A : Table ι) (hb : 0 < β) (hp : ‖A.P‖ ≤ l) :
    A.opt β invTwo ≤ Real.pi * β * l^2 := by
  rw [opt,response,current,transfer,div_le_iff₀ (Z_pos _ _),raw,Finset.sum_comm,
    Z,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  apply (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (inv_coeff hb (A.E j) (A.E i)) (sq_nonneg _)).trans
  rw [← Finset.mul_sum,mul_right_comm (Real.pi*β) (l^2)]
  exact mul_le_mul_of_nonneg_left ((col_bound A.P j).trans (pow_le_pow_left₀ (norm_nonneg _) hp _))
    (by positivity)

lemma modes_bound {H : Op ι} (h : H.IsHermitian) (i : ι) : |(modes H).1 i| ≤ ‖H‖ := by
  have hu := frame_modes h
  have hv : ((modes H).2ᴴ)ᴴ * (modes H).2ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, hu.right]
  have hh := (entry_norm _ i i).trans (rotate_bound hv H)
  rw [Matrix.conjTranspose_conjTranspose,hu.diag,energy,Matrix.diagonal_apply_eq] at hh
  simpa using hh

lemma table_P_bound {H : Op ι} (h : H.IsHermitian) (P : Op ι) :
    ‖(table H P).P‖ ≤ ‖P‖ := by
  have hv : ((modes H).2ᴴ)ᴴ * (modes H).2ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose,(frame_modes h).right]
  simpa only [table,Matrix.conjTranspose_conjTranspose] using rotate_bound hv P

def envelope (β l : ℝ) := 72^2 * Real.pi * β * l^4
lemma envelope_nn (hb : 0 < β) (l : ℝ) : 0 ≤ envelope β l := by unfold envelope; positivity

lemma finite_envelope {H P : Op ι} (hb : 0 < β) (h : H.IsHermitian)
    (hh : ‖H‖ ≤ 36 * l) (hp : ‖P‖ ≤ l) :
    (table H P).opt β invTwo ≤ Real.pi * β * l^2 ∧ (table H P).opt β 1 ≤ envelope β l := by
  have hi := (table H P).inv_moment hb ((table_P_bound h P).trans hp)
  refine ⟨hi,?_⟩
  calc
    _ ≤ (table H P).opt β (fun x => (72*l)^2 * invTwo x) := by
      apply Table.mono _ hb
      intro i j he
      have hv : |(table H P).E i - (table H P).E j| ≤ 72*l :=
        (abs_sub _ _).trans ((add_le_add ((modes_bound h i).trans hh)
          ((modes_bound h j).trans hh)).trans_eq (by ring))
      rw [Pi.one_apply,invTwo,← div_eq_mul_inv,one_le_div (sq_pos_of_pos (sub_pos.mpr he))]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
    _ ≤ _ := by
      rw [Table.mult,envelope]
      exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (by ring)

end Thermal
