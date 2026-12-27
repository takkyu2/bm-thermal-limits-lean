module

public import Thermal.Mixture

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} {μ β : ℝ}

lemma abs_sg (s : Bool) : |sg s| = 1 := by cases s <;> norm_num [sg]
lemma occ_bound (s : Bool) : |occ s| ≤ 1 := by cases s <;> norm_num [occ]
lemma right_bound (a : Bool) (s : Spin) : |rightN a s| ≤ 1 := occ_bound _

lemma order_bound (a : Bool) (s : Spin) (c : Color) : |orderX a s c| ≤ 1 := by
  unfold orderX
  split <;> simp [abs_sg]

lemma pair_bound (a b : Bool) (s t : Spin) : |pairX a b s t| ≤ 4 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Color, (1:ℝ) := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (order_bound _ _ _) (order_bound _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp [Color]

lemma local_bound (hμ : InWindow μ) (a : Bool) (s : Spin) : |localV μ a s| ≤ 12 := by
  obtain ⟨h,k⟩ := hμ
  cases a <;> cases hh : s 0 <;> simp [localV,charge,sg,hh,abs_le] <;>
    try constructor
  all_goals linarith

lemma bond_bound (hμ : InWindow μ) (a b : Bool) (s t : Spin) :
    |localV μ a s - pairX a b s t| ≤ 16 := by
  apply (abs_sub _ _).trans
  linarith [local_bound hμ a s,pair_bound a b s t]

lemma quantum_bound (a : Cuts L) : ‖quantum a‖ ≤ 4 * L := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin L, (4:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · simp
      · exact drive_norm _
    _ = _ := by simp [mul_comm]

lemma P_bound (z : Label L) : ‖heldP z‖ ≤ L := by
  apply energy_norm (by positivity)
  intro x
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Pi.one_apply,one_mul]
  exact (Finset.sum_le_sum (s := Finset.univ) fun _ _ => right_bound _ _).trans_eq (by simp)

variable [NeZero L]

lemma H_bound (hμ : InWindow μ) (z : Label L) : ‖heldH μ z‖ ≤ 20 * L := by
  have hd : ‖energy (fun x => potential μ (bad z) (hold z x))‖ ≤ 16 * L := by
    apply energy_norm (by positivity)
    intro x
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum fun _ _ => bond_bound hμ _ _ _ _).trans_eq ?_
    simp [mul_comm]
  exact (norm_sub_le _ _).trans (by linarith [quantum_bound (bad z)])

omit [NeZero L] in
lemma sum_cut (p : Finset (Fin L)) (C : ℝ) :
    ∑ i, (if i ∈ p then C else 0) = p.card * C := by simp

omit [NeZero L] in
lemma quantum_diff (z w : Label L) (p : Finset (Fin L)) (h : ∀ i, i ∉ p → z i = w i) :
    ‖quantum (bad z) - quantum (bad w)‖ ≤ p.card * 4 := by
  rw [quantum,quantum,← Finset.sum_sub_distrib,← sum_cut p 4]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : i ∈ p
  · cases hz : bad z i <;> cases hw : bad w i <;> simp [hi,drive_norm]
  · simp [hi,bad,h i hi]
    exact sub_self _

def bondV (μ : ℝ) (z : Label L) (x : Row L) (i : Fin L) :=
  localV μ (bad z i) (hold z x i) -
    pairX (bad z i) (bad z (i+1)) (hold z x i) (hold z x (i+1))

lemma potential_diff (hμ : InWindow μ) (z w : Label L) (p : Finset (Fin L))
    (h : ∀ i, i ∉ p → z i = w i) (x : Row L) :
    |potential μ (bad z) (hold z x) - potential μ (bad w) (hold w x)| ≤ p.card * 64 := by
  let d (i : Fin L) := if i ∈ p then (32:ℝ) else 0
  have hd : ∑ i, d i = p.card * 32 := sum_cut _ _
  have hd' : ∑ i, d (i+1) = p.card * 32 := (Equiv.sum_comp (Equiv.addRight (1:Fin L)) d).trans hd
  change |(∑ i, bondV μ z x i) - ∑ i, bondV μ w x i| ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, (d i + d (i+1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hh : |bondV μ z x i - bondV μ w x i| ≤ 32 :=
        (abs_sub _ _).trans <| (add_le_add (bond_bound hμ _ _ _ _)
          (bond_bound hμ _ _ _ _)).trans_eq (by norm_num)
      by_cases hi : i ∈ p
      · refine hh.trans ?_
        simp [d,hi]
        split <;> norm_num
      by_cases hj : i+1 ∈ p
      · simpa [d,hi,hj] using hh
      simp [bondV,d,hi,hj,bad,hold,h i hi,h (i+1) hj]
      exact sub_self _
    _ = _ := by rw [Finset.sum_add_distrib,hd,hd']; ring

lemma held_diff (hμ : InWindow μ) (z w : Label L) (p : Finset (Fin L))
    (h : ∀ i, i ∉ p → z i = w i) :
    ‖heldH μ z - heldH μ w‖ ≤ p.card * 68 := by
  unfold heldH
  rw [sub_sub_sub_comm,energy_sub]
  exact (norm_sub_le _ _).trans
    ((add_le_add (energy_norm (by positivity) _ (potential_diff hμ z w p h))
      (quantum_diff z w p h)).trans_eq (by ring))

end Thermal
