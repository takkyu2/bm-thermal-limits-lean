module

public import Thermal.Flow

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {s : Parts} {i j : ℕ}

lemma ProperParts.subset (hs : ProperParts s) {t : Parts} (h : t ⊆ s) : ProperParts t :=
  fun he => hs (h he)
lemma ProperParts.erase (hs : ProperParts s) (i : ℕ) : ProperParts (s.erase i) :=
  hs.subset (Finset.erase_subset _ _)
lemma proper_insert (hi : 0 < i) (hs : ProperParts s) : ProperParts (insert i s) := by
  simp [ProperParts,hi.ne,show 0 ∉ s from hs]

lemma down_bias (hs : ProperParts s) (f : ℕ → ℝ) (hf : Monotone f) :
    ∑ j ∈ s, down s j * f j ≤ ∑ j ∈ s, (j:ℝ) * f j := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s h ih =>
    have hn : i ∉ s := fun he => (h i he).false
    have ho := hs.subset (Finset.subset_insert i s)
    have he : ∑ j ∈ s, down s j * (f i - f j) ≤
        ∑ j ∈ insert i s, down (insert i s) j * (f i - f j) := by
      rw [Finset.sum_insert hn,sub_self,mul_zero,zero_add]
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hf (h j hj).le))
      rw [down,down,residue_tail _ _ hn hj]
      refine le_mul_of_one_le_right (down_nn ho hj) ?_
      apply le_add_of_nonneg_right
      exact div_nonneg_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) i])
        (sub_nonpos.mpr (land_strict (ho.pos hj) (h j hj)).le)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,down_sum hs,down_sum ho] at he
    rw [Finset.sum_insert hn,Finset.sum_insert hn]
    unfold partSize at he
    rw [Finset.sum_insert hn,Nat.cast_add,Finset.sum_insert hn] at he
    linarith [ih ho]

lemma down_collision (hs : ProperParts s) (hi : i+1 ∈ s) (hj : i ∈ s) :
    down s (i+1) = 0 := by
  rw [down,residue,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Nat.ne_of_lt (Nat.lt_succ_self _),hj⟩)
    (by rw [down_frac (hs.pos hi) (hs.pos hj) (Nat.succ_ne_self _),lift_land,sub_self,zero_div]),
    mul_zero]

lemma up_frac (hne : i ≠ j) :
    residueFactor liftPole 2 (liftPole i) j =
      (liftPole i-land j)/(liftPole i-liftPole j) := by
  have hh := sub_ne_zero.mpr (lift_strict.injective.ne hne)
  rw [residueFactor]
  field_simp
  unfold land liftPole
  ring

lemma up_collision (h : i+1 ∈ s) : up s i = 0 := by
  have he : opening s i = 0 := by
    unfold opening
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Nat.succ_ne_self i,h⟩)
      (by rw [up_frac (Nat.succ_ne_self i).symm,lift_land,sub_self,zero_div])
  simp [up,he]

end Thermal
