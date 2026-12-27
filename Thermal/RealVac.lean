module

public import Thermal.VacLight

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {L : ℕ}

lemma CAR.vac_symm {d : κ → Op ι} (h : CAR d)
    (he : ∀ i, ∃ j z, (d i)ᵀ = (z:ℂ) • (d j)ᴴ) :
    (vac d)ᵀ = vac d := by
  have ht : vac d * (vac d)ᵀ = (vac d)ᵀ := by
    apply h.fix
    intro i
    obtain ⟨j,z,hz⟩ := he i
    have ha := congrArg Matrix.conjTranspose (h.kill j)
    rw [Matrix.conjTranspose_mul,show (vac d)ᴴ = vac d from vac_star ..,
      Matrix.conjTranspose_zero] at ha
    apply Matrix.transpose_injective
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,hz,Matrix.mul_smul,ha,smul_zero,
      Matrix.transpose_zero]
  have hk := congrArg Matrix.transpose ht
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,ht] at hk
  exact hk

lemma F_transpose (s : SpinBits L) : ((chain L).F s)ᵀ = (chain L).F s := by
  have he : ((chain L).F s)ᵀ = ((chain L).F s)ᴴ := by
    ext x y
    simp [Matrix.transpose_apply,Matrix.conjTranspose_apply,chain,Register.wire,permOp]
  exact he.trans ((chain L).hf _).eq

lemma X_transpose (i : Fin L) : ((chain L).X i)ᵀ = (chain L).X i :=
  Matrix.diagonal_transpose _

lemma chi_transpose (m : Major L) :
    ((chain L).χ m)ᵀ = ((-1:ℂ)^m.val) • (chain L).χ m := by
  rw [Wire.χ,Matrix.transpose_smul,Matrix.transpose_mul,F_transpose,X_transpose,Wire.fx]
  obtain ⟨j,rfl|rfl⟩ := major_cases m <;> simp only [siteM_even,siteM_odd]
  · simp [signB,belowM,evenM,Even.neg_one_pow (even_two_mul _)]
  · simp [signB,belowM,oddM,Odd.neg_one_pow (odd_two_mul_add_one _),smul_neg]

variable [NeZero L]

lemma mode_transpose (x : ℝ) :
    ((chain L).mode x)ᵀ = ((chain L).mode (L-x))ᴴ := by
  rw [Wire.mode_adj]
  simp only [Wire.mode,Wire.linM,Matrix.transpose_smul,Matrix.transpose_sum,chi_transpose,
    smul_smul,← mul_pow,ωneg,ωsub,ωend,map_neg,starRingEnd_self_apply,
    neg_one_mul,mul_neg_one]

lemma ns_vac_symm (L : ℕ) [NeZero L] : (nsVac L)ᵀ = nsVac L := by
  apply (chain L).ann_car.vac_symm
  intro i
  exact ⟨i.rev,1,by rw [Wire.ann,Wire.ann,one_smul,mode_transpose,ns_rev]⟩

lemma ram_mirror {i : Fin L} (h : i ≠ 0) : ram (-i) = L - ram i := by
  rw [ram,ram,Fin.val_neg,ite_eq_right h,Nat.cast_sub i.isLt.le]

lemma rZero_transpose (L : ℕ) [NeZero L] :
    ((chain L).rZero)ᵀ = Complex.I • ((chain L).rZero)ᴴ := by
  rw [Wire.rZero,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_smul,
    mode_transpose,mode_transpose,sub_zero,sub_self,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.star_def,conj_ico,
    Complex.conj_I,smul_comm Complex.I ico,smul_add Complex.I,smul_smul Complex.I (-Complex.I),
    mul_neg,Complex.I_mul_I,neg_neg,one_smul,add_comm]

lemma ram_vac_symm (L : ℕ) [NeZero L] : (vac (chain L).rAnn)ᵀ = vac (chain L).rAnn := by
  apply (chain L).rAnn_car.vac_symm
  intro i
  by_cases h : i = 0
  · exact ⟨i,Complex.I,by rw [Wire.rAnn,ite_eq_left h,rZero_transpose]⟩
  · exact ⟨-i,1,by rw [Wire.rAnn,Wire.rAnn,ite_eq_right h,ite_eq_right (neg_ne_zero.mpr h),
        mode_transpose,ram_mirror h,one_smul]⟩

lemma Line.ortho_sign {P T : Op ι} (p : Line P) (hs : Pᵀ = P) (ht : Tᵀ * T = 1)
    {z : ℂ} (he : T * P = z • P) : ∃ b, T * P = signB b • P := by
  have hh := congrArg Matrix.transpose he
  rw [Matrix.transpose_mul,hs,Matrix.transpose_smul,hs] at hh
  have hv : (z*z) • P = P := by
    calc
      _ = (z • P) * (z • P) := by rw [Matrix.smul_mul,Matrix.mul_smul,p.sq,smul_smul]
      _ = _ := by nth_rw 1 [← hh]; rw [← he,Matrix.mul_assoc,← Matrix.mul_assoc Tᵀ,ht,Matrix.one_mul,p.sq]
  have h2 : z*z = 1 := by simpa [Matrix.trace_smul,p.tr] using congrArg Matrix.trace hv
  rcases mul_eq_zero.mp (show (z-1)*(z+1) = 0 by linear_combination h2) with hl|hl
  · exact ⟨false,by rw [he,sub_eq_zero.mp hl]; rfl⟩
  · exact ⟨true,by rw [he,eq_neg_of_add_eq_zero_left hl]; rfl⟩

end Thermal
