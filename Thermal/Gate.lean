module

public import Thermal.Normal
public import Thermal.Edge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ}

def spinO (a : Cuts L) (i : Fin L) : Op (Row L) :=
  energy fun x => sg (physical (a i) (x i)).2.1
def wholeO (a : Cuts L) := ∑ i, spinO a i
def orderOp (i : Fin L) := bundle (fun _ => (chain L).X i)

lemma spin_erg (a : Cuts L) : ringP a =
    ((L:ℂ)/2) • (1:Op (Row L)) + (1/2:ℂ) • wholeO a := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [ringP,energy,scalarP,Pi.one_apply,one_mul,Matrix.diagonal_apply_eq,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,wholeO,spinO,
      Matrix.sum_apply,Complex.ofReal_sum]
    have he : (L:ℂ) / 2 = ∑ _ : Fin L, (1/2:ℂ) := by simp; ring
    rw [he,mul_one,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rightN
    cases (physical (a i) (x i)).2.1 <;> norm_num [sg,occ]
  · simp [ringP,energy,wholeO,spinO,h,Matrix.sum_apply]

lemma spin_good {a : Cuts L} {i : Fin L} (h : a i = false) : spinO a i = orderOp i := by
  ext x y
  rw [spinO,orderOp,bundle_apply]
  change energy _ x y = ∏ c, energy (fun u : SpinBits L => sg (u i)) (colors L x c) (colors L y c)
  by_cases e : x = y
  · subst y
    simp [energy,h,physical,parity_sg,colors]
  · obtain ⟨c,hc⟩ := not_forall.mp (fun he => e ((colors L).injective (funext he)))
    rw [energy,Matrix.diagonal_apply,ite_eq_right e]
    exact (Finset.prod_eq_zero (Finset.mem_univ c)
      (by rw [energy,Matrix.diagonal_apply,ite_eq_right hc])).symm

lemma spin_herm (a : Cuts L) (i : Fin L) : (spinO a i)ᴴ = spinO a i := (herm_energy _).eq
lemma spin_norm (a : Cuts L) (i : Fin L) : ‖spinO a i‖ ≤ 1 :=
  energy_norm zero_le_one _ fun _ => (abs_sg _).le

lemma order_sq (i : Fin L) : orderOp i * orderOp i = 1 := by
  simp only [orderOp,bundle_mul,Wire.xx,bundle_one]

lemma order_drive (i : Fin L) : orderOp i * drive i = -(drive i * orderOp i) := by
  rw [← spin_good (a := clearRow L) (i := i) rfl,drive,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ext x y
  rw [spinO,energy,Matrix.diagonal_mul,Matrix.neg_apply,Matrix.mul_diagonal]
  by_cases h : x = toggle i c y
  · subst x
    simp [permOp,clearRow,physical,toggle,parity_flip]
    cases parity (y i) <;> simp [sg]
  · simp [permOp,h]

variable [NeZero L]
def seamJ (t : Bool) (i : Fin L) : ℝ := if t ∧ i.val+1 = L then -1 else 1
def hDiag (μ : ℝ) (a : Cuts L) (t : Bool) (i : Fin L) (x : Row L) :=
  localV μ (a i) (x i) - seamJ t i * pairX (a i) (a (i+1)) (x i) (x (i+1))
def gate (μ : ℝ) (a : Cuts L) (t : Bool) (i : Fin L) :=
  energy (hDiag μ a t i) - if a i then 0 else drive i
def rowHam (μ : ℝ) (a : Cuts L) (t : Bool) := ∑ i, gate μ a t i

lemma periodic_ham (μ : ℝ) (a : Cuts L) : rowHam μ a false = ringH μ a := by
  simp only [rowHam,gate,Finset.sum_sub_distrib,energy_sum,ringH]
  unfold potential
  simp [hDiag,seamJ,quantum]

lemma gate_herm (μ : ℝ) (a : Cuts L) (t : Bool) (i : Fin L) :
    (gate μ a t i)ᴴ = gate μ a t i := by
  rw [gate,Matrix.conjTranspose_sub,(herm_energy _).eq]
  split <;> simp [(drive_herm _).eq]

lemma gate_bound {μ : ℝ} (hμ : InWindow μ) (a : Cuts L) (t : Bool) (i : Fin L) :
    ‖gate μ a t i‖ ≤ 20 := by
  have hd : ‖energy (hDiag μ a t i)‖ ≤ 16 := by
    apply energy_norm (by norm_num)
    intro x
    apply (abs_sub _ _).trans
    rw [abs_mul,show |seamJ t i| = 1 by unfold seamJ; split <;> norm_num,one_mul]
    linarith [local_bound hμ (a i) (x i),pair_bound (a i) (a (i+1)) (x i) (x (i+1))]
  apply (norm_sub_le _ _).trans
  split
  · rw [norm_zero]; linarith
  · linarith [drive_norm i]

lemma gate_good (μ : ℝ) {a : Cuts L} (t : Bool) {i : Fin L} (ha : a i = false)
    (hb : a (i+1) = false) : gate μ a t i =
    ((-μ:ℝ):ℂ) • (1:Op (Row L)) - (seamJ t i:ℂ) • (∑ c, (strand L c).bond i) - drive i := by
  rw [gate,ha]
  simp only [Bool.false_eq_true,ite_false]
  congr 1
  ext x y
  simp only [Wire.bond,strand_X,energy,Matrix.diagonal_mul_diagonal,Matrix.sum_apply,
    Matrix.sub_apply,Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases h : x = y
  · simp [h,hDiag,ha,hb,localV,charge,pairX,orderX]
  · simp [h]

end Thermal
