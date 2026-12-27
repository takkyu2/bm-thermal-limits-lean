module

public import Thermal.Placement

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L] {s t : Parts}

def samePart (L : ℕ) (s : Parts) :=
  ∑ i ∈ s, ∑ j ∈ s, softSame ((i:ℝ)/L) ((j:ℝ)/L)
def crossPart (L : ℕ) (s t : Parts) :=
  ∑ i ∈ s, ∑ j ∈ t, softCross ((i:ℝ)/L) ((j:ℝ)/L)
def errorPart (L : ℕ) (s : Parts) := ∑ i ∈ s, singleError L i

lemma same_log (hs : Short L s) :
    (∑ i ∈ s, logSingle L i) +
      (∑ i ∈ s, ∑ j ∈ s.erase i, pairS L i j) =
    Real.log (partWeight s) + samePart L s + errorPart L s := by
  rw [log_partWeight,samePart,errorPart,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h0,h1⟩ := hs i hi
  rw [single_done h0 h1.le,← Finset.add_sum_erase s
    (fun j => softSame ((i:ℝ)/L) ((j:ℝ)/L)) hi]
  have he (j : ℕ) (hj : j ∈ s.erase i) :=
    pair_split (Finset.mem_erase.mp hj).1.symm h1.le (hs j (Finset.mem_erase.mp hj).2).2.le
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib]; ring

lemma whole_log (hs : Short L s) :
    (∑ i ∈ s, wholeRow L i) + (∑ i ∈ s, ∑ j ∈ s, pairS L i j) =
      Real.log (partWeight s) + samePart L s + errorPart L s := by
  rw [← same_log hs,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by
    rw [← Finset.add_sum_erase s (fun j => pairS L i j) hi,logSingle,add_assoc]

lemma whole_mirror (x : ℝ) : wholeRow L (L-x) = wholeRow L x := by
  have h := single_mirror (L:=L) x
  rw [logSingle,logSingle,pairS_both] at h
  exact add_right_cancel h

lemma soft_cross_symm (x y : ℝ) : softCross x y = softCross y x := by
  rw [softCross,softCross,add_comm x y,← smoothCos_neg (x-y),neg_sub]

lemma log_join (hs : Short L s) (ht : Short L t) :
    Real.log (probabilityR (joinModes L s t)) = Real.log (baseP L) +
      Real.log (partWeight s) + Real.log (partWeight t) +
      (samePart L s + samePart L t + 2*crossPart L s t) + (errorPart L s + errorPart L t) := by
  have hu : 0 ∉ joinModes L s t := fun h => (join_valid hs ht 0 h).1 rfl
  let S := joinModes L s t
  have he (x : ℝ) := join_scalar hs ht (pairS L x)
  have hb (x y : ℝ) : pairS L (L-x) y = softCross (x/L) (y/L) := by
    rw [pairS_back,opposite_split]
  rw [row_ratio _ hu,join_scalar hs ht (wholeRow L),
    join_scalar hs ht (fun x => ∑ j ∈ S, pairS L x (ram j))]
  simp only [S,he,pairS_both]
  simp only [whole_mirror,opposite_split,hb,Finset.sum_add_distrib]
  have hc : (∑ i ∈ t, ∑ j ∈ s, softCross ((i:ℝ)/L) ((j:ℝ)/L)) = crossPart L s t := by
    rw [Finset.sum_comm,crossPart]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => soft_cross_symm _ _
  rw [hc]
  unfold crossPart
  linarith [whole_log hs,whole_log ht]

def sameSum (L : ℕ) (p : Colored) := ∑ c, samePart L (p c)
def crossSum (L : ℕ) (p q : Colored) := ∑ c, crossPart L (p c) (q c)
def errorSum (L : ℕ) (p : Colored) := ∑ c, errorPart L (p c)
def softSum (L : ℕ) (p q : Colored) := sameSum L p + sameSum L q + 2*crossSum L p q

lemma joined_prob {p q : Colored} (hp : lightParts L p) (hq : lightParts L q) :
    ∏ c, probabilityR (joined L p q c) =
    (baseP L)^4 * multiW p * multiW q *
      Real.exp (softSum L p q + (errorSum L p + errorSum L q)) := by
  have hn (c : Color) : 0 < probabilityR (joined L p q c) :=
    prob_pos _ (bare_iff.mp (joined_bare hp hq) c)
  have hm := multiW_pos p
  have hk := multiW_pos q
  have hl := base_pos L
  apply Real.log_injOn_pos (Finset.prod_pos (fun c _ => hn c))
    (show 0 < _ from mul_pos (mul_pos (mul_pos (pow_pos hl _) hm) hk) (Real.exp_pos _))
  rw [Real.log_prod (fun c _ => (hn c).ne')]
  unfold joined
  rw [Finset.sum_congr rfl (fun c _ =>
    log_join (hp c) (hq c)),Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul (by positivity) hk.ne',Real.log_mul (by positivity) hm.ne',Real.log_pow,
    multiW,multiW,Real.log_prod (fun _ _ => (partWeight_pos _).ne'),
    Real.log_prod (fun _ _ => (partWeight_pos _).ne')]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Color,Fintype.card_fin,Nat.cast_ofNat,softSum,crossSum,sameSum,errorSum]
  ring

lemma full_error_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ L n : ℕ, 2*n ≤ L →
    ∀ p ∈ level n, |errorSum L p| ≤ C * n * mesh L ^ 2 := by
  obtain ⟨C,hc,he⟩ := single_bound
  refine ⟨C,hc,?_⟩
  intro L n hn p hp
  obtain ⟨_,hd⟩ := level_iff.mp hp
  rw [← hd,errorSum,degree]
  simp only [partSize,Nat.cast_sum,Finset.mul_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun c _ => ?_
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i hi => he L i (by have := member_le hi;omega)

end Thermal
