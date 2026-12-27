module

public import Thermal.Ram

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]
def grid (b : ℝ) (j : Major L) : ℝ := j.val + b

lemma ωperiod (x : ℝ) : ω L (2*L+x) = ω L x := by
  rw [ωadd,(ωone _).mpr ⟨1,by simp⟩,one_mul]

lemma ωgrid (b : ℝ) (m n : Major L) :
    (∑ p : Major L, conj (ω L (grid b p) ^ m.val) * (ω L (grid b p)) ^ n.val) =
      if m = n then 2*(L:ℂ) else 0 := by
  by_cases h : m = n
  · subst n
    simp only [map_pow,← mul_pow,ωunit',one_pow]
    simp [Major]
  rw [ite_eq_right h]
  let t : ℝ := n.val - (m.val:ℝ)
  have ht : |t| < 2*L := by
    have hn : (n.val:ℝ) < 2*L := by exact_mod_cast n.isLt
    have hm : (m.val:ℝ) < 2*L := by exact_mod_cast m.isLt
    unfold t
    exact abs_lt.mpr (by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m.val, Nat.cast_nonneg (α := ℝ) n.val])
  have he : ω L t ^ (2*L) = 1 := by
    rw [ωturn]
    exact (phase_one_iff _).mpr ⟨(n.val:ℤ)-m.val,by simp [t]⟩
  have hn : t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (mt Fin.ext (Ne.symm h)))
  calc
    _ = ω L (t*b) * ∑ p : Major L, (ω L t) ^ p.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_comm (conj _),ωpow,ωpow,ωpow,← ωsub,← ωadd]
      unfold grid t
      congr 1
      ring
    _ = 0 := by rw [major_geom _ he (ωne_one hn ht),mul_zero]

omit [NeZero L] in
lemma major_halves {α : Type} [AddCommMonoid α] (b : ℝ) (f : ℝ → α) :
    (∑ m : Major L, f (grid b m)) =
      ∑ j : Fin L, (f (j.val + b) + f ((L:ℝ) + j.val + b)) := by
  unfold grid
  rw [Fin.sum_univ_eq_sum_range (fun n => f ((n:ℝ)+b)),two_mul,Finset.sum_range_add,
    Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range (fun n => f ((n:ℝ)+b)),
    Fin.sum_univ_eq_sum_range (fun n => f ((L:ℝ) + n + b))]
  simp

lemma ns_halves {α : Type} [AddCommMonoid α] (f : ℝ → α)
    (h : ∀ x y, ω L x = ω L y → f x = f y) :
    (∑ m : Major L, f (grid (1/2) m)) =
      ∑ j : Fin L, (f (ns j) + f (-ns j)) := by
  rw [major_halves,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Equiv.sum_comp Fin.revPerm (fun j : Fin L => f (-ns j))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => h _ _ ?_
  change _ = ω L (-ns j.rev)
  rw [← ωperiod (-ns j.rev),ns,Fin.val_rev,Nat.cast_sub j.isLt]
  push_cast
  congr 1
  ring

lemma ram_halves {α : Type} [AddCommMonoid α] (f : ℝ → α)
    (h : ∀ x y, ω L x = ω L y → f x = f y) :
    (∑ m : Major L, f (grid 0 m)) =
      ∑ j : Fin L, (f (ram j) + if j = 0 then f L else f (-ram j)) := by
  rw [major_halves,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Equiv.sum_comp (Equiv.neg _) (fun j : Fin L => if j = 0 then f L else f (-ram j))]
  simp only [add_zero,Equiv.neg_apply,neg_eq_zero,ram]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · simp [hj]
  · rw [ite_eq_right hj]
    apply h
    rw [← ωperiod (-(((-j).val:ℝ))),Fin.val_neg,ite_eq_right hj,Nat.cast_sub j.isLt.le]
    congr 1
    ring

namespace Wire
variable {ι : Type} [Fintype ι] [DecidableEq ι] (w : Wire ι L)

omit [NeZero L] in
lemma mode_congr {x y : ℝ} (h : ω L x = ω L y) : w.mode x = w.mode y := by simp [mode,h]

lemma inversion (b : ℝ) (m : Major L) :
    (2 * amp L) • (∑ p : Major L, conj (ω L (grid b p) ^ m.val) • w.mode (grid b p)) =
      w.χ m := by
  simp only [mode,linM,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have hL : (2:ℂ) * L ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne L)
  calc
    _ = ∑ n : Major L, if m = n then w.χ n else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_smul]
      have eq :
          (∑ p : Major L, 2 * amp L * (conj (ω L (grid b p) ^ m.val) *
            (amp L * ω L (grid b p) ^ n.val))) =
          (2*(L:ℂ))⁻¹ * (if m = n then 2*(L:ℂ) else 0) := by
        rw [← ωgrid b m n,← amp_sq,Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [eq]
      split <;> simp only [inv_mul_cancel₀ hL,one_smul,mul_zero,zero_smul]
    _ = _ := Fintype.sum_ite_eq _ _

end Wire

end Thermal
