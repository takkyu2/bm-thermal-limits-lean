module

public import Thermal.Bare

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L] {s t : Parts} {i : ℕ}

def Short (L : ℕ) (s : Parts) := ∀ i ∈ s, 0 < i ∧ 2*i < L
def twoEnds (S : Config L) := ∀ i ∈ S, i ≠ 0 ∧ 2*i.val ≠ L

def rightK (L : ℕ) [NeZero L] (i : ℕ) : Fin L := ⟨i%L,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩
def leftK (L : ℕ) [NeZero L] (i : ℕ) := -(rightK L i)
def joinModes (L : ℕ) [NeZero L] (s t : Parts) := s.image (rightK L) ∪ t.image (leftK L)
def firstEnd (S : Config L) : Parts := (S.filter fun i => 2*i.val < L).image Fin.val
def lastEnd (S : Config L) : Parts := (S.filter fun i => L < 2*i.val).image (fun i => L-i.val)

lemma right_val (h : Short L s) (hi : i ∈ s) : (rightK L i).val = i := by
  exact Nat.mod_eq_of_lt (by have := h i hi; omega)
lemma right_ne (h : Short L s) (hi : i ∈ s) : rightK L i ≠ 0 := by
  rw [ne_eq,Fin.ext_iff,right_val h hi,Fin.val_zero]
  exact (h i hi).1.ne'
lemma left_val (h : Short L s) (hi : i ∈ s) : (leftK L i).val = L-i := by
  change (-(rightK L i)).val = _
  rw [Fin.val_neg,ite_eq_right (right_ne h hi),right_val h hi]

omit [NeZero L] in
lemma Short.proper (h : Short L s) : ProperParts s := fun he => (h 0 he).1.false
lemma right_inj (h : Short L s) : InjOn (rightK L) (s:Set ℕ) := by
  intro i hi j hj he
  exact (right_val h hi).symm.trans ((congrArg Fin.val he).trans (right_val h hj))
lemma left_inj (h : Short L s) : InjOn (leftK L) (s:Set ℕ) :=
  fun _ hi _ hj he => right_inj h hi hj (neg_injective he)

lemma disjoint_ends (hs : Short L s) (ht : Short L t) :
    Disjoint (s.image (rightK L)) (t.image (leftK L)) := by
  rw [Finset.disjoint_left]
  intro k hk h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
  have he' := congrArg Fin.val he
  rw [right_val hs hi,left_val ht hj] at he'
  have := hs i hi
  have := ht j hj
  omega

lemma join_valid (hs : Short L s) (ht : Short L t) :
    twoEnds (joinModes L s t) := by
  intro k hk
  rcases Finset.mem_union.mp hk with hr|hl
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨right_ne hs hi,by rw [right_val hs hi]; exact (hs i hi).2.ne⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
  rw [ne_eq,Fin.ext_iff,Fin.val_zero,left_val ht hi]
  have hh := ht i hi
  omega

lemma first_join (hs : Short L s) (ht : Short L t) : firstEnd (joinModes L s t) = s := by
  apply Finset.ext
  intro i
  simp only [firstEnd,Finset.mem_image,Finset.mem_filter,joinModes,Finset.mem_union]
  constructor
  · rintro ⟨k,⟨(⟨j,hj,rfl⟩|⟨j,hj,rfl⟩),h⟩,rfl⟩
    · rwa [right_val hs hj]
    rw [left_val ht hj] at h
    have := ht j hj
    omega
  exact fun hi => ⟨rightK L i,⟨Or.inl ⟨i,hi,rfl⟩,by rw [right_val hs hi]; exact (hs i hi).2⟩,
    right_val hs hi⟩

lemma last_join (hs : Short L s) (ht : Short L t) : lastEnd (joinModes L s t) = t := by
  apply Finset.ext
  intro i
  simp only [lastEnd,Finset.mem_image,Finset.mem_filter,joinModes,Finset.mem_union]
  constructor
  · rintro ⟨k,⟨(⟨j,hj,rfl⟩|⟨j,hj,rfl⟩),h⟩,rfl⟩
    · rw [right_val hs hj] at h
      have := hs j hj
      omega
    rw [left_val ht hj,Nat.sub_sub_self (by have := ht j hj;omega)]
    exact hj
  intro hi
  have hh := ht i hi
  exact ⟨leftK L i,⟨Or.inr ⟨i,hi,rfl⟩,by rw [left_val ht hi];omega⟩,by rw [left_val ht hi];omega⟩

lemma unpack_ends {S : Config L} (h : twoEnds S) :
    Short L (firstEnd S) ∧ Short L (lastEnd S) ∧ joinModes L (firstEnd S) (lastEnd S) = S := by
  have hs : Short L (firstEnd S) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hg,hu⟩ := Finset.mem_filter.mp hj
    exact ⟨Nat.pos_of_ne_zero (fun he => (h j hg).1 (Fin.ext he)),hu⟩
  have ht : Short L (lastEnd S) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hg,hu⟩ := Finset.mem_filter.mp hj
    constructor <;> omega
  refine ⟨hs,ht,?_⟩
  apply Finset.ext
  intro k
  rw [joinModes,Finset.mem_union]
  constructor
  · rintro (hh|hh)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
      have ht' := right_val hs hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      rw [Fin.ext ht']
      exact (Finset.mem_filter.mp hj).1
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
    have ht' := left_val ht hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [Nat.sub_sub_self j.isLt.le] at ht'
    rw [Fin.ext ht']
    exact (Finset.mem_filter.mp hj).1
  intro hk
  rcases (h k hk).2.lt_or_gt with hlt|hgt
  · have hi : k.val ∈ firstEnd S := Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,hlt⟩,rfl⟩
    exact Or.inl (Finset.mem_image.mpr ⟨_,hi,Fin.ext (right_val hs hi)⟩)
  have hi : L-k.val ∈ lastEnd S := Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,hgt⟩,rfl⟩
  exact Or.inr (Finset.mem_image.mpr ⟨_,hi,Fin.ext ((left_val ht hi).trans (Nat.sub_sub_self k.isLt.le))⟩)

lemma join_sum {A : Type} [AddCommMonoid A] (hs : Short L s) (ht : Short L t) (f : Fin L → A) :
    ∑ i ∈ joinModes L s t, f i =
    (∑ i ∈ s, f (rightK L i)) + (∑ i ∈ t, f (leftK L i)) := by
  rw [joinModes,Finset.sum_union (disjoint_ends hs ht),Finset.sum_image (right_inj hs),
    Finset.sum_image (left_inj ht)]

end Thermal
