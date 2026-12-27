module

public import Thermal.RealVac

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]

def stepBits (s : SpinBits L) : SpinBits L := fun k => s (k-1)
def spinStep (L : ℕ) [NeZero L] := permOp (stepBits (L := L))

lemma step_bit (s : SpinBits L) (j : Fin L) : stepBits s (j+1) = s j := by
  simp [stepBits]

lemma step_inj : Function.Injective (stepBits (L := L)) := by
  intro x y h
  funext j
  rw [← step_bit x j,← step_bit y j,h]

lemma step_ortho (L : ℕ) [NeZero L] : (spinStep L)ᵀ * spinStep L = 1 := by
  ext i j
  simp only [spinStep,permOp,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul]
  simp [step_inj.eq_iff]

lemma step_X (j : Fin L) : spinStep L * (chain L).X j = (chain L).X (j+1) * spinStep L := by
  ext x y
  change (spinStep L * energy (fun u : SpinBits L => sg (u j))) x y =
    (energy (fun u : SpinBits L => sg (u (j+1))) * spinStep L) x y
  rw [energy,energy,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : x = stepBits y
  · rw [h,step_bit,mul_comm]
  · simp [spinStep,permOp,h]

lemma step_F (s : SpinBits L) :
    spinStep L * (chain L).F s = (chain L).F (stepBits s) * spinStep L := by
  change permOp stepBits * permOp ((singleReg L).put s) =
    permOp ((singleReg L).put (stepBits s)) * permOp stepBits
  rw [perm_mul,perm_mul]
  rfl

def restM (L : ℕ) [NeZero L] : SpinBits L := fun k => decide (k ≠ 0)
def carry (i : Fin L) := if i = 0 then restM L else bitAt (0 : Fin L)
def control (L : ℕ) [NeZero L] :=
  let a := (chain L).Z 0
  let b := (chain L).F (restM L)
  (1/2:ℂ) • (1 + a + b - a*b)

lemma control_comm (s : SpinBits L) :
    Commute (control L) ((chain L).F s) := by
  have ha : Commute ((chain L).Z 0) ((chain L).F s) := (chain L).fc _ _
  have hb : Commute ((chain L).F (restM L)) ((chain L).F s) := (chain L).fc _ _
  exact ((((Commute.one_left _).add_left ha).add_left hb).sub_left (ha.mul_left hb)).smul_left _

lemma ctrl_first (L : ℕ) [NeZero L] :
    control L * (chain L).X 0 =
      (chain L).X 0 * (chain L).F (restM L) * control L := by
  let w := chain L
  let a := w.Z 0
  let b := w.F (restM L)
  let x := w.X 0
  have ha : a * x = -(x*a) := by simp [a,x,Wire.zx]
  have hb : b * x = x*b := by simp [b,x,w.fx,restM,signB]
  have hba : b*a = a*b := w.fc _ _
  have hbb : b*b = 1 := w.invF _
  change ((1/2:ℂ) • (1+a+b-a*b)) * x = x * b * ((1/2:ℂ) • (1+a+b-a*b))
  rw [Matrix.smul_mul,Matrix.mul_smul]
  congr 1
  have haxb : a*(x*b) = -(x*(a*b)) := by rw [← mul_assoc,ha,neg_mul,mul_assoc]
  have hbab : b*(a*b) = a := by rw [← mul_assoc,hba,mul_assoc,hbb,mul_one]
  noncomm_ring [ha,hb,hba,hbb,haxb,hbab]

lemma ctrl_rest (i : Fin L) (h : i ≠ 0) :
    control L * (chain L).X i =
      (chain L).X i * (chain L).Z 0 * control L := by
  let w := chain L
  let a := w.Z 0
  let b := w.F (restM L)
  let x := w.X i
  have ha : a * x = x*a := by simp [a,x,Wire.zx,h]
  have hb : b * x = -(x*b) := by simp [b,x,w.fx,restM,signB,h]
  have haa : a*a = 1 := w.z_square _
  change ((1/2:ℂ) • (1+a+b-a*b)) * x = x * a * ((1/2:ℂ) • (1+a+b-a*b))
  rw [Matrix.smul_mul,Matrix.mul_smul]
  congr 1
  have haxb : a*(x*b) = x*(a*b) := by rw [← mul_assoc,ha,mul_assoc]
  have haab : a*(a*b) = b := by rw [← mul_assoc,haa,one_mul]
  noncomm_ring [ha,hb,haa,haxb,haab]

lemma ctrl_X (i : Fin L) : control L * (chain L).X i =
    (chain L).X i * (chain L).F (carry i) * control L := by
  rw [carry]
  split
  · subst i; exact ctrl_first _
  · exact ctrl_rest _ (by assumption)

lemma ctrl_sq (L : ℕ) [NeZero L] : control L * control L = 1 := by
  let a := (chain L).Z 0
  let b := (chain L).F (restM L)
  have ha : a*a = 1 := (chain L).z_square _
  have hb : b*b = 1 := (chain L).invF _
  have hba : b*a = a*b := (chain L).fc _ _
  have he : (1+a+b-a*b)*(1+a+b-a*b) = (4:ℂ) • (1:OneOp L) := by
    rw [show (4:ℂ) = 1+1+1+1 by norm_num]
    simp only [add_smul,one_smul]
    have hbab : b*(a*b) = a := by rw [← mul_assoc,hba,mul_assoc,hb,mul_one]
    have haab : a*(a*b) = b := by rw [← mul_assoc,ha,one_mul]
    noncomm_ring [ha,hb,hba,hbab,haab]
  unfold control
  dsimp only
  rw [Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul]
  norm_num

lemma ctrl_transpose (L : ℕ) [NeZero L] : (control L)ᵀ = control L := by
  simp only [control,Wire.Z,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_sub,
    Matrix.transpose_mul,Matrix.transpose_one,F_transpose]
  rw [(chain L).fc (restM L)]

def translate (L : ℕ) [NeZero L] (b : Bool) :=
  (if b then (chain L).Z 0 else 1) * (control L * spinStep L)

lemma trans_ortho (L : ℕ) [NeZero L] (b : Bool) :
    (translate L b)ᵀ * translate L b = 1 := by
  have hk : (if b then (chain L).Z 0 else 1)ᵀ * (if b then (chain L).Z 0 else 1) = 1 := by
    cases b
    · simp
    · simp [Wire.Z,F_transpose,Wire.invF]
  unfold translate
  rw [Matrix.transpose_mul,mul_assoc,← mul_assoc _ (if b then _ else _),hk,one_mul,
    Matrix.transpose_mul,ctrl_transpose,mul_assoc,← mul_assoc (control L),ctrl_sq,one_mul,step_ortho]

end Thermal
