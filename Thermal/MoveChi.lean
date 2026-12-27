module

public import Thermal.Move

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]

def atM (j : Fin L) (b : Bool) := if b then oddM j else evenM j

omit [NeZero L] in
lemma atM_eq (j : Fin L) (b : Bool) : (atM j b).val = 2*j.val + b.toNat := by
  cases b <;> rfl

lemma move_mask (j : Fin L) (b : Bool) :
    toggleSet (carry (j+1)) (stepBits (belowM (atM j b))) = belowM (atM (j+1) b) := by
  funext k
  obtain ⟨i,rfl⟩ := (Equiv.addRight (1:Fin L)).surjective k
  change (carry (j+1) (i+1) ^^ stepBits (belowM (atM j b)) (i+1)) =
      belowM (atM (j+1) b) (i+1)
  rw [step_bit]
  simp only [carry,ite_apply,restM,bitAt,belowM,atM_eq,Fin.ext_iff,Fin.val_zero,next_val,ne_eq]
  cases b <;> by_cases hj : j.val+1=L <;> by_cases hi : i.val+1=L <;>
    simp [hj,hi] <;> omega

lemma trans_F (s : SpinBits L) (b : Bool) :
    translate L b * (chain L).F s = (chain L).F (stepBits s) * translate L b := by
  unfold translate
  have h : Commute (if b then (chain L).Z 0 else 1) ((chain L).F (stepBits s)) := by
    split
    · exact (chain L).fc _ _
    · exact Commute.one_left _
  rw [mul_assoc,mul_assoc,step_F,← mul_assoc (control L),(control_comm _).eq,
    ← mul_assoc,← mul_assoc,h.eq,mul_assoc,mul_assoc]

def seamMul (j : Fin L) (b : Bool) : ℂ := if j.val+1=L then signB b else 1

lemma trans_X (j : Fin L) (b : Bool) : translate L b * (chain L).X j =
    seamMul j b • ((chain L).X (j+1) * (chain L).F (carry (j+1)) * translate L b) := by
  let k := if b then (chain L).Z 0 else 1
  have hk : k * (chain L).X (j+1) = seamMul j b • ((chain L).X (j+1) * k) := by
    have hj : j+1=0 ↔ j.val+1=L := by
      rw [Fin.ext_iff,next_val,Fin.val_zero]
      split <;> omega
    cases b <;> by_cases h : j.val+1=L <;>
      simp [k,seamMul,Wire.zx,signB,h,hj]
  have hc : Commute k ((chain L).F (carry (j+1))) := by
    unfold k
    split
    · exact (chain L).fc _ _
    · exact Commute.one_left _
  change k * (control L * spinStep L) * _ = _ • (_ * (k * (control L * spinStep L)))
  rw [mul_assoc,mul_assoc,step_X,← mul_assoc (control L),ctrl_X,
    ← mul_assoc,← mul_assoc,← mul_assoc,hk,Matrix.smul_mul,mul_assoc _ k,hc.eq]
  simp only [Matrix.smul_mul,mul_assoc]

lemma trans_chi (j : Fin L) (a b : Bool) : translate L b * (chain L).χ (atM j a) =
    seamMul j b • ((chain L).χ (atM (j+1) a) * translate L b) := by
  have ht (i : Fin L) : siteM (atM i a) = i := by cases a <;> simp [atM]
  have ha : axisM (atM j a) = axisM (atM (j+1) a) := by cases a <;> simp [atM]
  rw [Wire.χ,Wire.χ,ht,ht,ha,Matrix.mul_smul,← mul_assoc,trans_X,
    Matrix.smul_mul,mul_assoc,trans_F,← mul_assoc,mul_assoc _ ((chain L).F (carry _)),
    Wire.ff,move_mask,Matrix.smul_mul,smul_comm (axisM _)]

lemma trans_pow {x : ℝ} {b : Bool} (h : ω L x ^ (2*L) = signB b)
    (j : Fin L) (a : Bool) : ω L x ^ (atM (j+1) a).val =
      ω L x ^ 2 * (ω L x ^ (atM j a).val * seamMul j b) := by
  rw [atM_eq,atM_eq,next_val,seamMul]
  split
  · rename_i hj
    rw [← mul_assoc,← pow_add,
      show 2+(2*j.val+a.toNat) = 2*L+a.toNat by omega,pow_add _ (2*L),h]
    cases b <;> simp [signB]
  · rw [mul_one,← pow_add,show 2+(2*j.val+a.toNat) = 2*(j.val+1)+a.toNat by omega]

lemma trans_mode {x : ℝ} {b : Bool} (h : ω L x ^ (2*L) = signB b) :
    (chain L).mode x * translate L b = ω L x ^ 2 • (translate L b * (chain L).mode x) := by
  rw [Wire.mode,Wire.linM,major_sum,Matrix.smul_mul,Matrix.mul_smul,smul_comm _ (amp L)]
  congr 1
  nth_rw 1 [← Equiv.sum_comp (Equiv.addRight (1:Fin L)) (fun j =>
    ω L x ^ (evenM j).val • (chain L).χ (evenM j) +
    ω L x ^ (oddM j).val • (chain L).χ (oddM j))]
  rw [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul,mul_add,smul_add]
  have he (a : Bool) :
      ω L x ^ (atM (i+1) a).val • (chain L).χ (atM (i+1) a) * translate L b =
        ω L x ^ 2 • (translate L b * (ω L x ^ (atM i a).val • (chain L).χ (atM i a))) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,trans_chi,smul_smul,smul_smul,trans_pow h,mul_assoc]
  exact congrArg₂ (· + ·) (he false) (he true)

lemma trans_r (i : Fin L) : (chain L).rAnn i * translate L false =
    ω L (ram i) ^ 2 • (translate L false * (chain L).rAnn i) := by
  unfold Wire.rAnn
  split
  · subst i
    have h0 := trans_mode (b:=false) (x:=0) (L:=L) (by simp [signB])
    have hL := trans_mode (b:=false) (x:=L) (L:=L) (by simp [ωend,signB,pow_mul])
    simp [Wire.rZero,ram,add_mul,mul_add,h0,hL,ωend]
  exact trans_mode (ωram i)

lemma trans_create (i : Fin L) : translate L false * ((chain L).rAnn i)ᴴ =
    ω L (ram i) ^ 2 • (((chain L).rAnn i)ᴴ * translate L false) := by
  unfold Wire.rAnn
  split
  · subst i
    have h0 := trans_mode (b:=false) (x:=0) (L:=L) (by simp [signB])
    have hL := trans_mode (b:=false) (x:=-(L:ℝ)) (L:=L) (by simp [ωneg,ωend,signB,pow_mul])
    simp [Wire.rZero,ram,add_mul,mul_add,h0,hL,Wire.mode_adj,ωneg,ωend]
  rw [Wire.mode_adj,trans_mode (b:=false) (x:=-ram i) (by rw [ωneg,← map_pow,ωram,map_one]; rfl),
    smul_smul,← mul_pow,ωneg,ωunit,one_pow,one_smul]

lemma trans_ns_vac (L : ℕ) [NeZero L] :
    ∃ b, translate L true * nsVac L = signB b • nsVac L := by
  apply (ns_line L).ortho_sign (ns_vac_symm L) (trans_ortho L true)
  exact (chain L).ann_car.scalar_vac (one_dim L) (fun j => ⟨j,_,trans_mode (ωns j)⟩)

lemma trans_r_vac (L : ℕ) [NeZero L] :
    ∃ b, translate L false * ramProj L ∅ = signB b • ramProj L ∅ := by
  simp only [ramProj,sector_nil]
  apply ((chain L).rAnn_car.line (one_dim L)).ortho_sign (ram_vac_symm L) (trans_ortho L false)
  exact (chain L).rAnn_car.scalar_vac (one_dim L) (fun j => ⟨j,_,trans_r j⟩)

end Thermal
