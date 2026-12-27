module

public import Thermal.Entropy
public import Thermal.RowBounds

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} {μ : ℝ}

def broken (a : Cuts L) := Finset.univ.filter fun i => a i = true
def defects (a : Cuts L) : ℝ := ∑ i, if a i then (1:ℝ) else 0

lemma defects_card (a : Cuts L) : defects a = (broken a).card := by
  simp [defects,broken]
lemma defects_nn (a : Cuts L) : 0 ≤ defects a := by rw [defects_card]; positivity

lemma quantum_cost (a : Cuts L) :
    ‖quantum a - quantum (clearRow L)‖ ≤ 4 * defects a := by
  rw [quantum,quantum,← Finset.sum_sub_distrib,defects,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  cases hi : a i <;> simp [clearRow,drive_norm]

lemma one_cost (hμ : InWindow μ) (a : Bool) (s : Spin) :
    9 * (if a then (1:ℝ) else 0) ≤ localV μ a s - localV μ false s := by
  obtain ⟨h1,h2⟩ := hμ
  cases a <;> cases he : s 0 <;> norm_num [localV,charge,sg,he] <;> linarith

lemma pair_cost (a b : Bool) (s t : Spin) :
    pairX a b s t - pairX false false s t ≤
      (if a then (1:ℝ) else 0) + if b then 1 else 0 := by
  have ht : |sg (s 0) * sg (t 0)| = 1 := by rw [abs_mul,abs_sg,abs_sg,one_mul]
  cases a <;> cases b <;> norm_num [pairX,Fin.sum_univ_four,orderX] <;>
    linarith [neg_le_abs (sg (s 0) * sg (t 0))]

variable [NeZero L]

lemma potential_cost (hμ : InWindow μ) (a : Cuts L) (x : Row L) :
    7 * defects a ≤ potential μ a x - potential μ (clearRow L) x := by
  let d (i : Fin L) := if a i then (1:ℝ) else 0
  have hs : ∑ i, d (i+1) = defects a := Equiv.sum_comp (Equiv.addRight (1:Fin L)) d
  calc
    _ = ∑ i, (9*d i - (d i + d (i+1))) := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hs]
      change _ = 9 * defects a - (defects a + defects a)
      ring
    _ ≤ _ := by
      rw [potential,potential,← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      change 9 * (if a i then (1:ℝ) else 0) -
        ((if a i then (1:ℝ) else 0) + if a (i+1) then 1 else 0) ≤ _
      simp only [clearRow]
      linarith [one_cost hμ (a i) (x i),pair_cost (a i) (a (i+1)) (x i) (x (i+1))]

lemma defect_cost (hμ : InWindow μ) (a : Cuts L) (ρ : Ensemble (Row L)) :
    ρ.obs (ringH μ (clearRow L)) + 3 * defects a ≤ ρ.obs (ringH μ a) := by
  have hp := ρ.law.mono (f := fun _ => 7 * defects a) (potential_cost hμ a)
  rw [Law.const,Law.sub] at hp
  have hq := ρ.obs_bound (quantum a - quantum (clearRow L))
  have hd := (le_abs_self _).trans (hq.trans (quantum_cost a))
  rw [map_sub] at hd
  simp only [ringH,map_sub,Ensemble.diag]
  linarith

def defectCount (μ β : ℝ) (L : ℕ) [NeZero L] :=
  (traceM μ β L).avg (fun x => defects x.2)
def filledEnergy (μ β : ℝ) (L : ℕ) [NeZero L] :=
  (traceM μ β L).avg (fun x => (eigenM μ x).obs (ringH μ (clearRow L)))

lemma near_full (hμ : InWindow μ) {β : ℝ} (hb : 0 < β) (ρ : Ensemble (Row L)) :
    filledEnergy μ β L + 3 * defectCount μ β L ≤
      ρ.obs (ringH μ (clearRow L)) + L * Real.log 32 / β := by
  have he := (traceM μ β L).mono (fun x => defect_cost hμ x.2 (eigenM μ x))
  rw [Law.add,Law.mul] at he
  exact he.trans (row_entropy μ hb ρ)

lemma defectCount_nonneg (μ β : ℝ) (L : ℕ) [NeZero L] :
    0 ≤ defectCount μ β L := Law.pos _ fun _ => defects_nn _

lemma defect_small (hμ : InWindow μ) {β : ℝ} (hb : 0 < β) (L : ℕ) [NeZero L] :
    3 * defectCount μ β L ≤ L * Real.log 32 / β := by
  have he := (traceM μ β L).mono (fun x => near_full hμ hb (eigenM μ x))
  rw [Law.const,Law.add,Law.const] at he
  change filledEnergy μ β L + _ ≤ filledEnergy μ β L + _ at he
  linarith

end Thermal
