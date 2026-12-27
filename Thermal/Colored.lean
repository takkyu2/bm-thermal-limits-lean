module

public import Thermal.PartBalance

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {s : Parts} {i : ℕ}

lemma descend_data (hs : ProperParts s) (hi : i ∈ s) (hd : down s i ≠ 0) :
    ProperParts (descend s i) ∧ i-1 ∈ insert 0 (descend s i) ∧
    i ∉ descend s i ∧ advance (descend s i) (i-1) = s := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hs.pos hi).ne'
  have hn : i ∉ s := fun h => hd (down_collision hs hi h)
  rw [descend,Nat.succ_sub_one]
  by_cases he : i = 0
  · subst i
    rw [ite_eq_left rfl]
    refine ⟨hs.erase _,Finset.mem_insert_self ..,Finset.notMem_erase _ _,?_⟩
    rw [advance,Finset.erase_eq_of_notMem (hs.erase _),Finset.insert_erase hi]
  rw [ite_eq_right (by omega)]
  refine ⟨proper_insert (Nat.pos_of_ne_zero he) (hs.erase _),by simp,by simp,?_⟩
  rw [advance,Finset.erase_insert (by simp [hn]),Finset.insert_erase hi]

lemma descend_size (hs : ProperParts s) (hi : i ∈ s) (hd : down s i ≠ 0) :
    partSize (descend s i) + 1 = partSize s := by
  obtain ⟨_,h0,h1,h2⟩ := descend_data hs hi hd
  rw [← advance_size h0 (by rwa [Nat.sub_add_cancel (hs.pos hi)]),h2]

abbrev Colored := Color → Parts
def legal (p : Colored) := ∀ c, ProperParts (p c)
def degree (p : Colored) := ∑ c, partSize (p c)
def multiW (p : Colored) := ∏ c, partWeight (p c)
def level (n : ℕ) : Finset Colored := by
  classical
  exact (Fintype.piFinset (fun _ : Color => (Finset.range (n+1)).powerset)).filter
    (fun p => legal p ∧ degree p = n)

variable {p : Colored} {c : Color} {n : ℕ}

lemma part_le (hi : i ∈ s) : i ≤ partSize s :=
  Finset.single_le_sum (f:=fun j => j) (fun _ _ => Nat.zero_le _) hi
lemma color_le (p : Colored) (c : Color) : partSize (p c) ≤ degree p :=
  Finset.single_le_sum (f:=fun j => partSize (p j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
lemma member_le (hi : i ∈ p c) : i ≤ degree p := (part_le hi).trans (color_le p c)
lemma level_iff : p ∈ level n ↔ legal p ∧ degree p = n := by
  classical
  rw [level,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  rw [Fintype.mem_piFinset]
  intro c
  rw [Finset.mem_powerset]
  exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le ((member_le hi).trans_eq h.2))

lemma multiW_pos (p : Colored) : 0 < multiW p := Finset.prod_pos fun _ _ => partWeight_pos _

def above (p : Colored) (c : Color) (i : ℕ) := Function.update p c (advance (p c) i)
def below (p : Colored) (c : Color) (i : ℕ) := Function.update p c (descend (p c) i)

lemma legal.replace (h : legal p) (c : Color) (hs : ProperParts s) :
    legal (Function.update p c s) := by
  intro j
  by_cases he : j = c
  · subst j; simpa using hs
  rw [Function.update_of_ne he]; exact h _

lemma degree_replace (p : Colored) (c : Color) (s : Parts) :
    degree (Function.update p c s) + partSize (p c) = degree p + partSize s := by
  rw [degree,degree,← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ (fun j => partSize (p j)) (Finset.mem_univ c),Function.update_self]
  have hh : (∑ j ∈ Finset.univ.erase c, partSize (Function.update p c s j)) =
      ∑ j ∈ Finset.univ.erase c, partSize (p j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hh]; omega

lemma multiW_replace (p : Colored) (c : Color) (s : Parts) :
    multiW (Function.update p c s) =
    partWeight s * ∏ j ∈ Finset.univ.erase c, partWeight (p j) := by
  rw [multiW,← Finset.mul_prod_erase _ _ (Finset.mem_univ c),Function.update_self]
  exact congrArg (partWeight s * ·) (Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

end Thermal
