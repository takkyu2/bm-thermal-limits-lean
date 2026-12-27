module

public import Thermal.Quad

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

lemma site_next (i : Fin L) (h : i.val + 1 ≠ L) : (i+1).val = i.val + 1 := by
  rw [next_val,ite_eq_right h]
lemma site_end (i : Fin L) (h : i.val + 1 = L) : i+1 = 0 := by
  exact Fin.ext (by rw [next_val,ite_eq_left h,Fin.val_zero])

lemma even_next (i : Fin L) : evenM i + 1 = oddM i := by
  apply Fin.ext
  rw [next_val]
  change (if 2*i.val+1 = 2*L then 0 else 2*i.val+1) = 2*i.val+1
  exact ite_eq_right (by omega)

lemma odd_next (i : Fin L) : oddM i + 1 = evenM (i+1) := by
  apply Fin.ext
  rw [next_val]
  change (if 2*i.val+1+1 = 2*L then 0 else 2*i.val+1+1) = 2*(i+1).val
  rw [next_val]
  split_ifs <;> omega

namespace Wire
variable (w : Wire ι L)
def bond (i : Fin L) := w.X i * w.X (i+1)
def seam (s : ℂ) (i : Fin L) (P : Op ι) :=
  if i.val + 1 = L then s • (w.bond i * P) else -w.bond i

lemma bond_adj (i : Fin L) : (w.bond i)ᴴ = w.bond i := by
  rw [bond,Matrix.conjTranspose_mul,(w.hx _).eq,(w.hx _).eq,w.xc]
lemma bond_norm [Nonempty ι] (i : Fin L) : ‖w.bond i‖ = 1 :=
  unit_norm (by rw [bond,Matrix.conjTranspose_mul,(w.hx _).eq,(w.hx _).eq,
    Matrix.mul_assoc,← Matrix.mul_assoc (w.X i),w.xx,Matrix.one_mul,w.xx])

lemma P_bond (i : Fin L) : w.parityOp * w.bond i = w.bond i * w.parityOp := by
  rw [bond,← Matrix.mul_assoc,w.parity_x,neg_mul,Matrix.mul_assoc,w.parity_x,
    Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

lemma link (s : ℂ) (i : Fin L) :
    Complex.I • (w.χ (oddM i) * w.jump s (oddM i)) = w.seam s i w.parityOp := by
  rw [jump,odd_next,Matrix.mul_smul,w.χmul,axisM_odd,axisM_even,siteM_odd,siteM_even,seam]
  have he : stepSign s (oddM i) = if i.val+1 = L then s else 1 := by
    change (if 2*i.val+1+1 = 2*L then s else 1) = _
    split_ifs <;> first | rfl | omega
  rw [he]
  by_cases h : i.val + 1 = L
  · have ha : belowM (oddM i) = every L := by
      funext j
      simp only [belowM,oddM,every]
      apply decide_eq_true
      omega
    have hb : belowM (evenM (i+1)) = blank L := by
      rw [site_end i h]
      funext j
      simp [belowM,evenM,blank]
    rw [ite_eq_left h,ite_eq_left h,ha,hb,bits_blank,smul_comm Complex.I,
      smul_smul Complex.I,show signB (every L (i+1)) = -1 from rfl,mul_one,mul_neg_one,mul_neg,
      Complex.I_mul_I,neg_neg,one_smul]
    rfl
  · have ha : belowM (oddM i) = belowM (evenM (i+1)) := by
      funext j
      simp only [belowM,oddM,evenM,site_next _ h]
      apply decide_eq_decide.mpr
      omega
    have hb : belowM (oddM i) (i+1) = false := by
      change decide (2*(i+1).val < 2*i.val+1) = false
      rw [site_next _ h]
      apply decide_eq_false
      omega
    rw [ite_eq_right h,ite_eq_right h,hb,ha,bits_same,w.f0,Matrix.mul_one,one_smul,
      smul_smul,show signB false = 1 from rfl,mul_one,mul_one,Complex.I_mul_I,neg_one_smul]
    rfl

lemma quad_seam (s : ℂ) :
    w.quad s = ∑ i, (- w.Z i + w.seam s i w.parityOp) := by
  rw [quad,major_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w.link,jump,even_next]
  have he : stepSign s (evenM i) = 1 := by
    rw [stepSign,ite_eq_right]
    simp only [evenM]
    omega
  rw [he,one_smul,w.χpair,smul_smul,Complex.I_mul_I,neg_one_smul]

def spinH := ∑ i, (-w.Z i - w.bond i)
def signedH (z : ℂ) := ∑ i, (-w.Z i + w.seam z i 1)

lemma spin_close [Nonempty ι] : ‖w.spinH - w.quad (-1)‖ ≤ 2 := by
  let e : Fin L := ⟨L-1,by have := NeZero.ne L; omega⟩
  rw [spinH,w.quad_seam,← Finset.sum_sub_distrib,Finset.sum_eq_single e]
  · have he : e.val + 1 = L := by simp only [e]; have := NeZero.ne L; omega
    rw [seam,ite_eq_left he,sub_eq_add_neg (-w.Z _),neg_one_smul,add_sub_add_left_eq_sub]
    apply (norm_sub_le _ _).trans
    rw [norm_neg,norm_neg,w.bond_norm]
    apply (add_le_add le_rfl (norm_mul_le _ _)).trans
    rw [w.bond_norm,parityOp,w.unitF]
    norm_num
  · intro i _ hi
    have h : i.val+1 ≠ L := by
      intro hh
      apply hi
      apply Fin.ext
      simp only [e]; omega
    rw [seam,ite_eq_right h,sub_eq_add_neg (-w.Z _),sub_self]
  · simp
end Wire

end Thermal
