module

public import Thermal.Occupy

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

def toll (x : ℝ) (j : Fin L) : ℝ := if ns j < x then 1 else 0
omit [NeZero L] in
lemma toll_nn (x : ℝ) (j : Fin L) : 0 ≤ toll x j := by unfold toll; split <;> norm_num

omit [NeZero L] in
lemma toll_sum {x : ℝ} (h : 0 ≤ x) :
    (∑ j : Fin L, toll x j) ≤ x+1 := by
  let s := Finset.univ.filter fun j : Fin L => ns j < x
  have ht : (∑ j : Fin L, toll x j) = s.card := by simp [s,toll]
  have hh : s.card ≤ ⌈x⌉₊ := by
    rw [← Finset.card_range ⌈x⌉₊]
    apply Finset.card_le_card_of_injOn Fin.val
    · intro i hi
      rw [Finset.mem_coe,Finset.mem_range]
      have hn := (Finset.mem_filter.mp hi).2
      unfold ns at hn
      exact_mod_cast (show (i.val:ℝ) < ⌈x⌉₊ by linarith [Nat.le_ceil x])
    · exact Fin.val_injective.injOn
  rw [ht]
  exact (Nat.cast_le.mpr hh).trans (Nat.ceil_lt_add_one h).le

omit [NeZero L] in
lemma ns_rev (i : Fin L) : ns i.rev = L - ns i := by
  rw [ns,ns,Fin.val_rev,Nat.cast_sub i.isLt]
  push_cast
  ring

lemma charge_count (w : Wire ι L) (ρ : Ensemble ι) {r : ℝ} (hr : 0 < r) :
    countQ w ρ ≤ 2*(r*L+1) + costQ w ρ / r := by
  have hL := Lpos L
  have hh (j : Fin L) :
      ρ.obs (numOp (w.ann j)) ≤ (toll (r*L) j + toll (r*L) j.rev) +
        Wire.disp L (ns j) * ρ.obs (numOp (w.ann j)) / r := by
    have hu := ρ.occ_le (w.mode_unit (ns j))
    change ρ.obs (numOp (w.ann j)) ≤ 1 at hu
    have he := div_nonneg (mul_nonneg (disp_nn (ns_lo j).le (ns_hi j).le)
      (ρ.positive (w.ann j))) hr.le
    by_cases h : ns j < r*L
    · rw [toll,ite_eq_left h]
      exact hu.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (toll_nn _ _)) he)
    by_cases k : ns j.rev < r*L
    · rw [show toll (r*L) j.rev = 1 from ite_eq_left k]
      exact hu.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (toll_nn _ _)) he)
    have d : r ≤ Wire.disp L (ns j) := by
      by_cases hb : 2*ns j ≤ L
      · apply le_trans _ (disp_left (ns_lo j).le hb)
        rw [le_div_iff₀ hL]
        linarith [ns_lo j]
      rw [← disp_rev (ns j),← ns_rev]
      apply le_trans _ (disp_left (ns_lo j.rev).le (by rw [ns_rev]; linarith))
      rw [le_div_iff₀ hL]
      linarith [ns_lo j.rev]
    apply le_add_of_nonneg_of_le (add_nonneg (toll_nn _ _) (toll_nn _ _))
    rw [le_div_iff₀ hr,mul_comm]
    exact mul_le_mul_of_nonneg_right d (ρ.positive _)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_div] at hs
  have ht : ∑ j : Fin L, toll (r*L) j.rev = ∑ j : Fin L, toll (r*L) j :=
    Equiv.sum_comp Fin.revPerm _
  rw [ht] at hs
  exact hs.trans (add_le_add (by linarith [toll_sum (L := L) (mul_nonneg hr.le hL.le)]) le_rfl)

def excCount (μ β : ℝ) (L : ℕ) [NeZero L] (c : Color) :=
  (traceM μ β L).avg fun x => countQ (strand L c) (eigenM μ x)

lemma thermal_count {μ β r : ℝ} (hμ : InWindow μ) (hb : 0 < β) (hr : 0 < r) (c : Color) :
    excCount μ β L c ≤ 2*(r*L+1) + (16 + L * Real.log 32 / β) / r := by
  have h := (traceM μ β L).mono fun x => charge_count (strand L c) (eigenM μ x) hr
  rw [Law.add,Law.const] at h
  simp only [div_eq_mul_inv,Law.mul'] at h
  apply h.trans
  rw [div_eq_mul_inv _ r]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (thermal_cost hμ hb c) (by positivity))

end Thermal
