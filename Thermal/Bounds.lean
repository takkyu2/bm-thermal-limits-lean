module

public import Thermal.Patch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι S A : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} [Fintype S]

namespace LocalBox

variable (M : LocalBox A S ι r) (τ : S → A)

def j (u : Fin M.m) := Complex.I • ((M.word τ).d u • (M.word τ).H u)

lemma sum_j : (M.block τ).J 1 = ∑ u, M.j τ u := by
  rw [(M.word τ).velocity,(M.word τ).comm_sum,Finset.smul_sum]
  rfl

lemma j_bound (u : Fin M.m) : ‖M.j τ u‖ ≤ (r : ℝ)^2 := by
  rw [j,norm_smul,Complex.norm_I,one_mul,norm_smul,Real.norm_eq_abs,sq]
  exact mul_le_mul (M.steps τ u) (M.bounded τ u) (norm_nonneg _) (by positivity)

lemma contact_bound :
    ‖comm (M.word τ).X (comm (energy (M.block τ).E) (M.word τ).X)‖ ≤
      (r:ℝ)^4 * Fintype.card S := by
  rw [(M.word τ).contact]
  calc
    _ ≤ ∑ _ : Fin M.m, (r:ℝ)^2 * r := by
      apply norm_sum_le_of_le
      intro i _
      rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (M.steps τ i) 2) (M.bounded τ i)
        (norm_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hm : (M.m:ℝ) ≤ r * (Fintype.card S : ℝ) := by exact_mod_cast M.count
      convert mul_le_mul_of_nonneg_right hm (show 0 ≤ (r:ℝ)^2 * r by positivity) using 1
      ring

lemma nested_bound (u v : Fin M.m) :
    ‖∑ w, comm (M.j τ w) (comm ((M.word τ).H u) (M.j τ v))‖ ≤
      (2*r:ℝ) * (4*(r:ℝ)^5) := by
  apply sparse_norm _ (M.near u ∪ M.near v) (by positivity)
  · have hn := (Finset.card_union_le (M.near u) (M.near v)).trans
      (Nat.add_le_add (M.width u) (M.width v))
    rw [two_mul]
    exact_mod_cast hn
  · intro w hw
    rw [Finset.mem_union,not_or] at hw
    have hl := ((M.far τ u w hw.1).symm.smul_left ((M.word τ).d w)).smul_left Complex.I
    have hr := ((((M.far τ v w hw.2).symm.smul_left ((M.word τ).d w)).smul_left
      Complex.I).smul_right ((M.word τ).d v)).smul_right Complex.I
    exact sub_eq_zero.mpr ((hl.mul_right hr).sub_right (hr.mul_right hl)).eq
  · intro w
    apply (norm_comm _ _).trans
    have hj : ‖comm ((M.word τ).H u) (M.j τ v)‖ ≤ 2 * r * (r:ℝ)^2 :=
      (norm_comm _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (M.bounded τ u) (by norm_num)) (M.j_bound τ v)
        (norm_nonneg _) (by positivity))
    convert mul_le_mul (mul_le_mul_of_nonneg_left (M.j_bound τ w) (by norm_num : (0:ℝ) ≤ 2))
      hj (norm_nonneg _) (by positivity) using 1
    ring

lemma double_bound :
    ‖comm ((M.block τ).J 1) (comm (energy (M.block τ).E) ((M.block τ).J 1))‖ ≤
      8*(r:ℝ)^8 * Fintype.card S := by
  rw [M.sum_j, (M.word τ).zero]
  have cl {α : Type} [Fintype α] (B : α → Op ι) (D : Op ι) :
      comm (∑ i, B i) D = ∑ i, comm (B i) D := by
    simp only [comm,Matrix.mul_sum,Matrix.sum_mul, Finset.sum_sub_distrib]
  have cr {α : Type} [Fintype α] (B : α → Op ι) (D : Op ι) :
      comm D (∑ i, B i) = ∑ i, comm D (B i) := by
    simp only [comm,Matrix.mul_sum,Matrix.sum_mul, Finset.sum_sub_distrib]
  rw [cl (M.word τ).H,cr]
  simp_rw [cr,cl]
  let b := (2*r:ℝ) * (4*(r:ℝ)^5)
  calc
    _ ≤ ∑ _u : Fin M.m, (r:ℝ)*b := by
      apply norm_sum_le_of_le
      intro u _
      apply sparse_norm _ (M.near u) (by unfold b; positivity)
      · exact_mod_cast M.width u
      · intro v hv
        have h : comm ((M.word τ).H u) (M.j τ v) = 0 := sub_eq_zero.mpr
          (((M.far τ u v hv).smul_right _).smul_right _).eq
        simp only [h]
        simp [comm]
      · exact fun v => M.nested_bound τ u v
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hm : (M.m:ℝ) ≤ r * (Fintype.card S : ℝ) := by exact_mod_cast M.count
      convert mul_le_mul_of_nonneg_right hm (show 0 ≤ (r:ℝ)*b by unfold b; positivity) using 1
      unfold b
      ring
end LocalBox

end Thermal
