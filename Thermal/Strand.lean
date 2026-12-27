module

public import Thermal.Tensor

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ}

lemma slot_X (c : Color) (i : Fin L) :
    slot c ((chain L).X i) = (strand L c).X i := by
  ext x y
  change (if ∀ d, d ≠ c → colors L x d = colors L y d then
    energy (fun u : SpinBits L => sg (u i)) (colors L x c) (colors L y c) else 0) = _
  rw [strand_X,energy,Matrix.diagonal_apply,energy,Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    simp [colors]
  · rw [ite_eq_right h]
    split
    · rename_i ha
      exact ite_eq_right (by
        intro hb
        apply h
        apply (colors L).injective
        funext d
        by_cases hd : d = c
        · subst d; exact hb
        exact ha d hd)
    · rfl

lemma slot_F (c : Color) (s : SpinBits L) :
    slot c ((chain L).F s) = (strand L c).F s := by
  ext x y
  change (if ∀ d, d ≠ c → colors L x d = colors L y d then
    permOp ((singleReg L).put s) (colors L x c) (colors L y c) else 0) = _

  change _ = (if x = (rowReg L c).put s y then 1 else 0)
  simp only [permOp,Matrix.of_apply,← ite_and]
  have h : (∀ d, d ≠ c → colors L x d = colors L y d) ∧
      colors L x c = (singleReg L).put s (colors L y c) ↔ x = (rowReg L c).put s y := by
    constructor
    · rintro ⟨ha,hb⟩
      funext i d
      by_cases hd : d = c
      · subst d
        simpa [colors,rowReg,singleReg,toggleSet] using congrFun hb i
      simpa [colors,rowReg,hd] using congrFun (ha d hd) i
    · rintro rfl
      exact ⟨fun d hd => by funext i; simp [colors,rowReg,hd],
        by funext i; simp [colors,rowReg,singleReg,toggleSet]⟩
  simp only [h]

lemma slot_Z (c : Color) (i : Fin L) :
    slot c ((chain L).Z i) = (strand L c).Z i := slot_F _ _
lemma slot_chi (c : Color) (m : Major L) :
    slot c ((chain L).χ m) = (strand L c).χ m := by
  simp only [Wire.χ,map_smul,slot_mul,slot_F,slot_X]
lemma slot_mode (c : Color) (x : ℝ) :
    slot c ((chain L).mode x) = (strand L c).mode x := by
  simp only [Wire.mode,Wire.linM,map_smul,map_sum,slot_chi]
lemma slot_ann (c : Color) (j : Fin L) :
    slot c ((chain L).ann j) = (strand L c).ann j := slot_mode _ _

variable [NeZero L]

lemma slot_bond (c : Color) (i : Fin L) :
    slot c ((chain L).bond i) = (strand L c).bond i := by
  simp only [Wire.bond,slot_mul,slot_X]
lemma slot_quad (c : Color) (z : ℂ) :
    slot c ((chain L).quad z) = (strand L c).quad z := by
  simp only [Wire.quad,Wire.jump,map_smul,slot_mul,map_sum,slot_chi]

lemma ringH_clear (μ : ℝ) :
    ringH μ (clearRow L) =
      ∑ c, (strand L c).spinH - ((L*μ:ℝ):ℂ) • (1:Op (Row L)) := by
  have hp : energy (potential μ (clearRow L)) =
      (∑ c, ∑ i, - (strand L c).bond i) - ((L*μ:ℝ):ℂ) • (1:Op (Row L)) := by
    ext x y
    rw [Finset.sum_comm]
    simp only [Wire.bond,strand_X,energy,Matrix.diagonal_mul_diagonal,
      Matrix.sub_apply,Matrix.sum_apply,Matrix.neg_apply,Matrix.smul_apply,
      Matrix.diagonal_apply,Matrix.one_apply]
    by_cases h : x = y
    · subst y
      simp [potential,clearRow,localV,charge,pairX,orderX,
        Finset.sum_sub_distrib,Finset.sum_neg_distrib]
      ring
    · simp [h]
  rw [ringH,hp,quantum]
  simp only [Wire.spinH,Finset.sum_sub_distrib,Finset.sum_neg_distrib,strand_Z,clearRow,
    Bool.false_eq_true,ite_false,drive]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i c => permOp (toggle i c))]
  abel

def nsVac (L : ℕ) [NeZero L] := vac (chain L).ann
def ground (L : ℕ) [NeZero L] := bundle fun _ => nsVac L

lemma one_dim (L : ℕ) : Fintype.card (SpinBits L) = 2^Fintype.card (Fin L) := by
  simp [SpinBits]
lemma ns_line (L : ℕ) [NeZero L] : Line (nsVac L) := (chain L).ann_car.line (one_dim L)
lemma ground_line (L : ℕ) [NeZero L] : Line (ground L) := bundle_line (fun _ => ns_line L)
lemma ground_kill (c : Color) (j : Fin L) : (strand L c).ann j * ground L = 0 := by
  rw [← slot_ann,slot_eq,ground,bundle_mul]
  ext x y
  rw [bundle_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ c)
  rw [ite_eq_left rfl,nsVac,(chain L).ann_car.kill]
  rfl

end Thermal
