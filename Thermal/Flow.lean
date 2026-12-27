module

public import Thermal.Residue

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def land (i : ℕ) : ℝ := (i:ℝ)*(i-1:ℝ)
def liftPole (i : ℕ) : ℝ := (i:ℝ)*(i+1:ℝ)
def down (s : Parts) := residue land (-2) s
def opening (s : Parts) (i : ℕ) :=
  ∏ j ∈ s.erase i, residueFactor liftPole 2 (liftPole i) j
def up (s : Parts) (i : ℕ) : ℝ :=
  if i = 0 then opening s i/8 else ((i:ℝ)+1/2)^2/(i+1) * opening s i

variable {s : Parts} {i j : ℕ}

lemma ProperParts.pos (hs : ProperParts s) (hi : i ∈ s) : 0 < i :=
  Nat.pos_of_ne_zero (fun h => hs (h ▸ hi))

lemma lift_strict : StrictMono liftPole := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold liftPole
  push_cast
  nlinarith

lemma lift_land (i : ℕ) : land (i+1) = liftPole i := by
  simp [land,liftPole,mul_comm]

lemma land_strict (hi : 0 < i) (h : i < j) : land i < land j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hi.trans h).ne'
  rw [lift_land,lift_land]
  exact lift_strict (Nat.lt_of_succ_lt_succ h)

lemma ProperParts.inject (hs : ProperParts s) : InjOn land (s:Set ℕ) := by
  intro i hi j hj h
  rcases lt_trichotomy i j with ht|ht|ht
  · exact False.elim ((land_strict (hs.pos hi) ht).ne h)
  · exact ht
  exact False.elim ((land_strict (hs.pos hj) ht).ne h.symm)

lemma down_sum (hs : ProperParts s) : ∑ i ∈ s, down s i = (partSize s:ℝ) :=
  (residue_identity (-2) hs.inject).1

lemma down_frac (hi : 0 < i) (hj : 0 < j) (hne : i ≠ j) :
    residueFactor land (-2) (land i) j = (land i-liftPole j)/(land i-land j) := by
  have h : land i ≠ land j := by
    rcases hne.lt_or_gt with ht|ht
    · exact (land_strict hi ht).ne
    exact (land_strict hj ht).ne'
  rw [residueFactor]
  have hh := sub_ne_zero.mpr h
  field_simp
  unfold land liftPole
  ring

lemma down_nn (hs : ProperParts s) (hi : i ∈ s) : 0 ≤ down s i := by
  unfold down residue
  apply mul_nonneg (by positivity)
  apply Finset.prod_nonneg
  intro j hj
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  rw [down_frac (hs.pos hi) (hs.pos hj) hne.symm]
  rcases hne.lt_or_gt with h|h
  · apply div_nonneg _ (sub_nonneg.mpr (land_strict (hs.pos hj) h).le)
    rw [← lift_land]
    rcases Nat.eq_or_lt_of_le (show j+1 ≤ i from h) with ht|ht
    · rw [ht,sub_self]
    exact sub_nonneg.mpr (land_strict (Nat.succ_pos _) ht).le
  apply div_nonneg_of_nonpos _ (sub_nonpos.mpr (land_strict (hs.pos hi) h).le)
  rw [← lift_land]
  exact sub_nonpos.mpr (land_strict (hs.pos hi) (by omega)).le

lemma up_sum (hs : ProperParts s) :
    (∑ i ∈ insert 0 s, up s i) = partSize s + (1/8:ℝ) := by
  let q := residue liftPole 2 s
  obtain ⟨hm,hv⟩ := residue_identity 2 (lift_strict.injective.injOn (s:=(s:Set ℕ)))
  have he : opening s 0 = 1 + ∑ i ∈ s, 2 * q i / (liftPole 0 - liftPole i) := by
    rw [opening,Finset.erase_eq_of_notMem hs]
    exact hv _ fun i hi => lift_strict.injective.ne (hs.pos hi).ne
  have ht (i : ℕ) (hi : i ∈ s) :
      2 * q i / (liftPole 0 - liftPole i) / 8 + up s i = q i := by
    have hn : 0 < (i:ℝ) := by exact_mod_cast hs.pos hi
    rw [up,ite_eq_right (hs.pos hi).ne',show q i = i * opening s i by rfl,liftPole,liftPole]
    simp only [Nat.cast_zero,zero_mul,zero_sub]
    field_simp
    ring
  change (∑ i ∈ s, q i) = _ at hm
  rw [Finset.sum_insert hs,up,ite_eq_left rfl,he,add_div,Finset.sum_div,add_assoc,
    ← Finset.sum_add_distrib,Finset.sum_congr rfl ht,hm,add_comm]

end Thermal
