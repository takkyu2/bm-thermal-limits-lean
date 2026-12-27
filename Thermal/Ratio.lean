module

public import Thermal.LogDet

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ}

def pairS (L : ℕ) (x y : ℝ) := logSin L (x-y) - logSin L (x+y)
def pairC (L : ℕ) (x y : ℝ) := logCos L (x-y) - logCos L (x+y)
def wholeRow (L : ℕ) (x : ℝ) := (∑ j : Fin L, pairS L x (ns j)) - ∑ j : Fin L, pairS L x (ram j)
def logSingle (L : ℕ) (x : ℝ) := wholeRow L x + pairS L x x

lemma pairS_symm (L : ℕ) (x y : ℝ) : pairS L x y = pairS L y x := by
  rw [pairS,pairS,logSin_swap,add_comm x y]

lemma sum_by_set {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
  rw [← Finset.sum_filter]
  simp

lemma logs_m1 (x y : ℝ) : logSin L (-x-y) = logSin L (x+y) := by
  rw [show -x-y = -(x+y) by ring,logSin_neg]
lemma logs_m2 (x y : ℝ) : logSin L (-x+y) = logSin L (x-y) := by
  rw [show -x+y = -(x-y) by ring,logSin_neg]
lemma signed_sums (S : Config L) :
    sineSum (sram S) (sram S) =
      sineSum (@ram L) ram - 2*(∑ i ∈ S, ∑ j : Fin L, pairS L (ram i) (ram j)) +
        2*(∑ i ∈ S, ∑ j ∈ S, pairS L (ram i) (ram j)) := by
  let f (i j : Fin L) := pairS L (ram i) (ram j)
  have he (i j : Fin L) :
      logSin L (sram S i - sram S j) =
        logSin L (ram i - ram j) -
        (if i ∈ S then f i j else 0) - (if j ∈ S then f j i else 0) +
        2 * (if i ∈ S then (if j ∈ S then f i j else 0) else 0) := by
    rw [show f j i = f i j from pairS_symm ..]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [sram,hi,hj,f,pairS,logs_m1,logs_m2]
    ring
  rw [sineSum,sineSum]
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hs : (∑ i, ∑ j, if j ∈ S then f j i else 0) =
      ∑ i, ∑ j, if i ∈ S then f i j else 0 := Finset.sum_comm
  rw [hs]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,sum_by_set,f]
  ring

lemma signed_cross (S : Config L) :
    sineSum (sram S) ns =
      sineSum (@ram L) ns - ∑ i ∈ S, ∑ j : Fin L, pairS L (ram i) (ns j) := by
  have he (i j : Fin L) :
      logSin L (sram S i - ns j) = logSin L (ram i - ns j) -
        (if i ∈ S then pairS L (ram i) (ns j) else 0) := by
    by_cases hi : i ∈ S <;> simp [sram,hi,pairS,logs_m1]
  simp only [sineSum,he,Finset.sum_sub_distrib,Finset.sum_ite_irrel,
    Finset.sum_const_zero,sum_by_set]

variable [NeZero L]

def baseP (L : ℕ) [NeZero L] := probabilityR (∅ : Config L)
lemma base_pos (L : ℕ) [NeZero L] : 0 < baseP L := prob_pos _ (by simp)
lemma log_base (L : ℕ) [NeZero L] :
    Real.log (baseP L) =
      Real.log (Real.sqrt 2) - L*Real.log (2*L) +
      sineSum (@ram L) ram - sineSum (@ram L) ns := by
  have he : sineSum (@ns L) ns = sineSum (@ram L) ram := by
    simp [sineSum,ram,ns]
  rw [baseP,log_prob ∅ (by simp),signed_sums,signed_cross,he]
  simp

lemma row_ratio (S : Config L) (hs : 0 ∉ S) :
    Real.log (probabilityR S) = Real.log (baseP L) +
      (∑ i ∈ S, wholeRow L (ram i)) + ∑ i ∈ S, ∑ j ∈ S, pairS L (ram i) (ram j) := by
  have he : sineSum (@ns L) ns = sineSum (@ram L) ram := by
    simp [sineSum,ram,ns]
  rw [log_prob S hs,signed_sums,signed_cross,he,log_base]
  simp only [wholeRow,Finset.sum_sub_distrib]
  ring

lemma row_split (S : Config L) (hs : 0 ∉ S) :
    Real.log (probabilityR S) = Real.log (baseP L) +
      ∑ i ∈ S, (logSingle L (ram i) + ∑ j ∈ S.erase i, pairS L (ram i) (ram j)) := by
  rw [row_ratio S hs,add_assoc,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase S (fun j => pairS L (ram i) (ram j)) hi,logSingle,add_assoc]

end Thermal
