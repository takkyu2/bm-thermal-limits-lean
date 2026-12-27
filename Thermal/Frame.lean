module

public import Thermal.Statement
public import Thermal.Split

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

structure Frame (H : Op ι) (E : κ → ℝ) (U : Matrix ι κ ℂ) : Prop where
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  diag : Uᴴ * H * U = energy E

lemma frame_modes {H : Op ι} (h : H.IsHermitian) :
    Frame H (modes H).1 (modes H).2 := by
  classical
  rw [modes, dite_eq_left h]
  refine ⟨h.eigenvectorUnitary.prop.1,h.eigenvectorUnitary.prop.2,?_⟩
  have hs := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star] at hs
  exact hs

lemma Frame.horiz {H : Op ι} {E : κ → ℝ} {U : Matrix ι κ ℂ} (h : Frame H E U) :
    H * U = U * energy E := by
  rw [← h.diag, ← Matrix.mul_assoc,← Matrix.mul_assoc,h.right,Matrix.one_mul]

lemma Frame.vert {H : Op ι} {E : κ → ℝ} {U : Matrix ι κ ℂ} (h : Frame H E U) :
    Uᴴ * H = energy E * Uᴴ := by
  rw [← h.diag,Matrix.mul_assoc (Uᴴ * H), h.right,Matrix.mul_one]

lemma Frame.recover {H : Op ι} {E : κ → ℝ} {U : Matrix ι κ ℂ} (h : Frame H E U) :
    H = U * energy E * Uᴴ := by
  rw [← h.horiz,Matrix.mul_assoc,h.right, Matrix.mul_one]

lemma Frame.change {H : Op ι} {E : κ → ℝ} {D : ν → ℝ}
    {U : Matrix ι κ ℂ} {V : Matrix ι ν ℂ} (h : Frame H E U) (k : Frame H D V) :
    Change E D (Uᴴ * V) := by
  constructor
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U,h.right,Matrix.one_mul,k.left]
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc V,k.right,Matrix.one_mul,h.left]
  · rw [← Matrix.mul_assoc,← h.vert, Matrix.mul_assoc,k.horiz,Matrix.mul_assoc]

omit [DecidableEq κ] in
lemma conjugate_mul (U : Matrix ι κ ℂ) (h : U * Uᴴ = 1) (X Y : Op ι) :
    Uᴴ * (X*Y) * U = (Uᴴ * X * U) * (Uᴴ * Y * U) := by
  rw [← Matrix.mul_assoc _ (Uᴴ * Y) U, ← Matrix.mul_assoc (Uᴴ * X * U),
    Matrix.mul_assoc (Uᴴ * X) U, h, Matrix.mul_one,Matrix.mul_assoc Uᴴ X]

omit [DecidableEq κ] in
lemma conjugate_comm (U : Matrix ι κ ℂ) (h : U * Uᴴ = 1) (X Y : Op ι) :
    Uᴴ * comm X Y * U = comm (Uᴴ * X * U) (Uᴴ * Y * U) := by
  rw [comm, Matrix.mul_sub, Matrix.sub_mul,conjugate_mul U h,conjugate_mul U h,comm]

lemma Frame.current {H : Op ι} {E : κ → ℝ} {U : Matrix ι κ ℂ} (h : Frame H E U) (P : Op ι) :
    (Table.mk E (Uᴴ * P * U)).current = Uᴴ * (Complex.I • comm H P) * U := by
  rw [Matrix.mul_smul, Matrix.smul_mul, conjugate_comm U h.right,h.diag]
  rfl

lemma Frame.same {H : Op ι} {E : κ → ℝ} {U : Matrix ι κ ℂ} (h : Frame H E U)
    (he : H.IsHermitian) (P : Op ι) (β : ℝ) (f : ℝ → ℝ) :
    Z β (table H P).E = Z β E ∧
    (table H P).opt β f = (Table.mk E (Uᴴ * P * U)).opt β f := by
  have h0 := frame_modes he
  have hc := h0.change h
  refine ⟨hc.partition _,?_⟩
  unfold Table.opt table
  rw [← hc.resp]
  congr 1
  rw [h.current,h0.current]
  let J := Complex.I • comm H P
  let V := (modes H).2
  change (Vᴴ * U)ᴴ * (Vᴴ * J * V) * (Vᴴ * U) = _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Vᴴ * J * V), Matrix.mul_assoc (Vᴴ * J) V Vᴴ,
    h0.right, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ V,
    ← Matrix.mul_assoc V, h0.right, Matrix.one_mul]

end Thermal
