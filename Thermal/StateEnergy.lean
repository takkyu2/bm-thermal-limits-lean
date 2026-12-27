module

public import Thermal.Parity

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]
abbrev Config (L : ℕ) := Finset (Fin L)
def nsE (L : ℕ) := E0 (@ns L)
def ramE (L : ℕ) (S : Config L) := E0 (@ram L) + ∑ j ∈ S, Wire.disp L (ram j)
def gapR (L : ℕ) (S : Config L) := ramE L S - nsE L
def Srow (L : ℕ) [NeZero L] := (chain L).signedH (-signB (nsBit L))

lemma single_NS (L : ℕ) [NeZero L] :
    (chain L).quad (-1) * nsVac L = (nsE L:ℂ) • nsVac L := by
  rw [Wire.quad_NS,Finset.sum_mul,nsE,E0,Complex.ofReal_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Wire.weighted,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_assoc,nsVac,(chain L).ann_car.kill,Matrix.mul_zero,smul_zero,zero_sub,
    Complex.ofReal_neg,neg_smul]

lemma single_R (S : Config L) :
    (chain L).quad 1 * ramProj L S = (ramE L S:ℂ) • ramProj L S := by
  have he : ∑ j ∈ S, Wire.disp L (ram j) =
      ∑ j : Fin L, if j ∈ S then Wire.disp L (ram j) else 0 := by
    rw [← Finset.sum_filter]; simp
  rw [Wire.quad_R,Finset.sum_mul,ramE,he,E0,← Finset.sum_add_distrib,
    Complex.ofReal_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Wire.weighted,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    ← numOp,ramProj,(chain L).rAnn_car.on_sector,Complex.ofReal_add,add_smul,
    Complex.ofReal_neg,neg_smul,sub_eq_neg_add]
  split <;> simp

lemma Wire.sign_action {ι : Type} [Fintype ι] [DecidableEq ι] (w : Wire ι L)
    (B : Op ι) (s b : ℂ) (h : w.parityOp * B = b • B) :
    w.signedH (s*b) * B = w.quad s * B := by
  rw [signedH,quad_seam,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.add_mul,Matrix.add_mul,seam,seam]
  split
  · rw [Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ w.parityOp,h,
      Matrix.mul_smul,smul_smul]
  · rfl

lemma vac_energy (L : ℕ) [NeZero L] :
    Srow L * nsVac L = (nsE L:ℂ) • nsVac L := by
  rw [Srow,← neg_one_mul (signB _),Wire.sign_action _ _ _ _ (ns_parity L),single_NS]

def branchAmp (S : Config L) (i : Fin L) :=
  ramProj L S * (chain L).X i * nsVac L

lemma branch_energy (S : Config L) (i : Fin L) :
    Srow L * branchAmp S i = (ramE L S:ℂ) • branchAmp S i := by
  let w := chain L
  have he : w.parityOp * branchAmp S i = (-signB (nsBit L)) • branchAmp S i := by
    unfold branchAmp w
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ramProj,Wire.parity_project,Matrix.mul_assoc (sector _ _) (chain L).parityOp,
      Wire.parity_x,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_assoc ((chain L).X i),
      ns_parity,Matrix.mul_smul,Matrix.mul_smul,neg_smul,Matrix.mul_assoc]
  rw [Srow,← one_mul (-signB _),Wire.sign_action _ _ _ _ he,branchAmp,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,single_R,Matrix.smul_mul,Matrix.smul_mul]

end Thermal
