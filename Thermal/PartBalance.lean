module

public import Thermal.PartWeight

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {s : Parts} {i j : ℕ}
lemma pair_balance (hj : 0 < j) (hne : i ≠ j) (hx : i+1 ≠ j) :
    pairMass (i+1) j ^ 2 * residueFactor land (-2) (land (i+1)) j =
      pairMass i j ^ 2 * residueFactor liftPole 2 (liftPole i) j := by
  have h0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have h1 : land (i+1) ≠ land j := by
    rcases hx.lt_or_gt with h|h
    · exact (land_strict (Nat.succ_pos _) h).ne
    exact (land_strict hj h).ne'
  rw [lift_land] at h1
  have h2 := sub_ne_zero.mpr (lift_strict.injective.ne hne)
  have h3 := sub_ne_zero.mpr h1
  rw [pairMass,pairMass,sq_abs,sq_abs,down_frac (Nat.succ_pos _) hj hx,up_frac hne,lift_land,
    Nat.cast_succ]
  field_simp
  unfold liftPole land
  ring

def advance (s : Parts) (i : ℕ) := insert (i+1) (s.erase i)
def descend (s : Parts) (i : ℕ) :=
  if i = 1 then s.erase i else insert (i-1) (s.erase i)

lemma massOne_step (i : ℕ) :
    massOne (i+1) * ((i:ℝ)+1) = massOne i * (((i:ℝ)+1/2)^2 / (i+1)) := by
  rw [massOne,massOne,half_succ]
  field_simp

lemma branch_flow (hs : ProperParts s) (hi : i ∈ insert 0 s) (hx : i+1 ∉ s) :
    partWeight (advance s i) * down (advance s i) (i+1) = partWeight s * up s i := by
  have hn : i+1 ∉ s.erase i := fun h => hx (Finset.mem_erase.mp h).2
  have he : (∏ j ∈ s.erase i, pairMass (i+1) j ^ 2) *
        (∏ j ∈ s.erase i, residueFactor land (-2) (land (i+1)) j) =
      (∏ j ∈ s.erase i, pairMass i j ^ 2) * opening s i := by
    rw [opening,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact pair_balance (hs.pos hj) hne.symm (fun e => hx (e.symm ▸ hj))
  rw [advance,part_insert hn,down,residue_head _ _ hn,Nat.cast_succ]
  calc
    _ = partWeight (s.erase i) * (massOne (i+1) * ((i:ℝ)+1)) *
        ((∏ j ∈ s.erase i, pairMass i j ^ 2) * opening s i) := by rw [← he];ring

    _ = _ := by
      rw [massOne_step,up]
      split
      · subst i
        have ht : ∏ j ∈ s.erase 0, pairMass 0 j ^ 2 = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hh : (j:ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_erase.mp hj).1
          simp [pairMass,hh]
        rw [ht,Finset.erase_eq_of_notMem hs,massOne,half_zero,Nat.cast_zero]
        ring
      · rename_i he
        have hi' := (Finset.mem_insert.mp hi).resolve_left he
        have ht := part_insert (Finset.notMem_erase i s)
        rw [Finset.insert_erase hi'] at ht
        rw [ht]; ring

lemma advance_size (hi : i ∈ insert 0 s) (hx : i+1 ∉ s) :
    partSize (advance s i) = partSize s + 1 := by
  rw [advance,partSize,Finset.sum_insert (by simp [hx]),partSize]
  by_cases h : i ∈ s
  · rw [← Finset.sum_erase_add _ _ h]
    omega
  have he := (Finset.mem_insert.mp hi).resolve_right h
  rw [Finset.erase_eq_of_notMem h,he]
  omega

lemma advance_proper (hs : ProperParts s) (i : ℕ) : ProperParts (advance s i) :=
  proper_insert (Nat.succ_pos _) (hs.erase i)

lemma descend_advance (hs : ProperParts s) (hi : i ∈ insert 0 s) (hx : i+1 ∉ s) :
    descend (advance s i) (i+1) = s := by
  rw [descend,advance,Finset.erase_insert (by simp [hx]),Nat.add_sub_cancel]
  split
  · have he : i = 0 := by omega
    rw [he,Finset.erase_eq_of_notMem hs]
  · exact Finset.insert_erase ((Finset.mem_insert.mp hi).resolve_left (by omega))

end Thermal
