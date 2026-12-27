module

public import Thermal.Colored

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {p : Colored} {n i : ℕ} {c : Color}

lemma rise_edge (hp : p ∈ level n) (hi : i ∈ insert 0 (p c)) (hh : i+1 ∉ p c) :
    above p c i ∈ level (n+1) ∧ i+1 ∈ (above p c i) c ∧
    below (above p c i) c (i+1) = p ∧
    multiW (above p c i) * down (above p c i c) (i+1) = multiW p * up (p c) i := by
  obtain ⟨hl,hd⟩ := level_iff.mp hp
  refine ⟨level_iff.mpr ⟨hl.replace c (advance_proper (hl c) i),?_⟩,?_,?_,?_⟩
  · have he := degree_replace p c (advance (p c) i)
    unfold above
    rw [advance_size hi hh] at he
    omega
  · rw [above,Function.update_self,advance]; exact Finset.mem_insert_self ..
  · rw [below,above,Function.update_self,descend_advance (hl c) hi hh,Function.update_idem,
      Function.update_eq_self]
  rw [above,Function.update_self,multiW_replace,multiW,← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  rw [mul_right_comm,branch_flow (hl c) hi hh,mul_right_comm]

lemma fall_edge (hp : p ∈ level (n+1)) (hi : i ∈ p c) (hh : down (p c) i ≠ 0) :
    below p c i ∈ level n ∧ i-1 ∈ insert 0 ((below p c i) c) ∧
    above (below p c i) c (i-1) = p ∧ i-1+1 = i ∧
    multiW p * down (p c) i = multiW (below p c i) * up (below p c i c) (i-1) := by
  obtain ⟨hl,hd⟩ := level_iff.mp hp
  obtain ⟨hs,h0,h1,h2⟩ := descend_data (hl c) hi hh
  have h3 : below p c i ∈ level n := by
    have he := degree_replace p c (descend (p c) i)
    refine level_iff.mpr ⟨hl.replace c hs,?_⟩
    unfold below
    have ht := descend_size (hl c) hi hh
    omega
  have h4 : above (below p c i) c (i-1) = p := by
    rw [above,below,Function.update_self,h2,Function.update_idem,Function.update_eq_self]
  have ht : i-1 ∈ insert 0 ((below p c i) c) := by rw [below,Function.update_self]; exact h0
  have hi' := Nat.sub_add_cancel ((hl c).pos hi)
  refine ⟨h3,ht,h4,hi',?_⟩
  have he := (rise_edge h3 ht (by rw [below,Function.update_self,hi']; exact h1)).2.2.2
  rwa [h4,hi'] at he

lemma colors_in (hp : legal p) : ∑ c, ∑ i ∈ insert 0 (p c), up (p c) i = degree p + (1/2:ℝ) := by
  simp only [fun c => up_sum (hp c),Finset.sum_add_distrib,degree,Nat.cast_sum]
  norm_num [Color]
lemma colors_out (hp : legal p) : ∑ c, ∑ i ∈ p c, down (p c) i = (degree p:ℝ) := by
  simp only [fun c => down_sum (hp c),degree,Nat.cast_sum]

end Thermal
