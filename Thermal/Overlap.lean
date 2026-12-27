module

public import Thermal.Wedge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

lemma overlap_det_aux {a b : Fin n → Op ι} (ha : CAR a) (hb : CAR b)
    (hc : Fintype.card ι = 2^Fintype.card (Fin n))
    (C : Matrix (Fin n) (Fin n) ℂ) (hC : ∀ i j, anti (a i) (b j)ᴴ = C i j • (1:Op ι)) :
    C.det * conj C.det = (vac b * vac a).trace * (vac (dualF a) * vac (dualF b)).trace := by
  let A := wedge (dualF a)
  let B := wedge (dualF b)
  have he : Aᴴ * (B * vac a) = C.det • vac a := by
    apply contracted_det
    · intro i
      rw [dualF,Matrix.conjTranspose_conjTranspose,ha.kill]
    · intro i j
      rw [dualF,Matrix.conjTranspose_conjTranspose]
      exact hC i j
  have ht := congrArg (fun X => Matrix.trace (X * Xᴴ)) he
  have hh : B * vac a * Bᴴ = (vac b * vac a).trace • vac (dualF b) :=
    wedge_sandwich (hb.line hc) hb.wedge_left (hb.dualF_car.line hc) hb.wedge_right _
  have hf : A * Aᴴ = vac (dualF a) := ha.wedge_right
  rw [Matrix.conjTranspose_smul,Complex.star_def,Matrix.smul_mul,Matrix.mul_smul,
    (ha.line hc).herm,(ha.line hc).sq,Matrix.trace_smul,Matrix.trace_smul,
    (ha.line hc).tr,smul_eq_mul,smul_eq_mul,mul_one] at ht

  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul,(ha.line hc).herm,← mul_assoc, mul_assoc Aᴴ,
    ← mul_assoc (B * vac a),mul_assoc B,(ha.line hc).sq,hh,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_mul_cycle,hf,smul_eq_mul] at ht
  exact ht.symm

def Transforms (K : Op ι) (d : Fin n → Op ι) :=
  ∀ i, ∃ z : ℂ, (d i)ᴴ * K = z • (K * ((d i)ᴴ)ᵀ)

lemma overlap_det {a b : Fin n → Op ι} (ha : CAR a) (hb : CAR b)
    (hc : Fintype.card ι = 2^Fintype.card (Fin n))
    {K : Op ι} (hk : Kᴴ*K=1) (hka : Transforms K a) (hkb : Transforms K b)
    (C : Matrix (Fin n) (Fin n) ℂ) (hC : ∀ i j, anti (a i) (b j)ᴴ = C i j • (1:Op ι)) :
    ‖C.det‖ = ‖(vac b * vac a).trace‖ := by
  have hh := overlap_det_aux ha hb hc C hC
  rw [← ha.flip_transpose hc hk hka,← hb.flip_transpose hc hk hkb,
    mul_assoc _ Kᴴ,← mul_assoc Kᴴ,← mul_assoc Kᴴ,hk,one_mul,← mul_assoc _ _ Kᴴ,
    Matrix.trace_mul_cycle,← mul_assoc Kᴴ,hk,one_mul,← Matrix.transpose_mul,Matrix.trace_transpose] at hh
  have he := congrArg norm hh
  rw [norm_mul,Complex.norm_conj,norm_mul] at he
  nlinarith [norm_nonneg C.det,norm_nonneg (vac b * vac a).trace]

end Thermal
