module

public import Thermal.Frame
public import Thermal.Trace

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

open scoped Kronecker
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma table_move {H : Op ι} (h : H.IsHermitian) (P : Op ι) (e : κ ≃ ι) (β : ℝ) (f : ℝ → ℝ) :
    let B := table (H.submatrix e e) (P.submatrix e e)
    Z β B.E = Z β (table H P).E ∧ B.opt β f = (table H P).opt β f := by
  let U := (modes H).2
  let V := U.submatrix e id
  have h0 : Frame H (modes H).1 U := frame_modes h
  have aux (X : Op ι) : Vᴴ * X.submatrix e e * V = Uᴴ * X * U := by
    unfold V
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    rfl
  have hv : Frame (H.submatrix e e) (modes H).1 V := by
    refine ⟨?_,?_,(aux H).trans h0.diag⟩
    · unfold V
      rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h0.left]
      rfl
    · unfold V
      rw [Matrix.conjTranspose_submatrix]
      change U.submatrix e (Equiv.refl ι) * Uᴴ.submatrix (Equiv.refl ι) e = _
      rw [Matrix.submatrix_mul_equiv,h0.right,Matrix.submatrix_one_equiv]
  have hs := hv.same (h.submatrix e) (P.submatrix e e) β f
  rw [aux P] at hs
  exact hs

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
lemma herm_mix {H : κ → Op ι} (h : ∀ k, (H k).IsHermitian) :
    (Matrix.blockDiagonal H).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.blockDiagonal_conjTranspose,show (fun k => (H k)ᴴ) = H from funext h]

lemma table_mix {H : κ → Op ι} (h : ∀ k, (H k).IsHermitian) (P : κ → Op ι) (β : ℝ) (f : ℝ → ℝ) :
    let B := table (Matrix.blockDiagonal H) (Matrix.blockDiagonal P)
    let Y := Table.mix (fun k => table (H k) (P k))
    Z β B.E = Z β Y.E ∧ B.opt β f = Y.opt β f := by
  let U k := (modes (H k)).2
  have h0 (k : κ) : Frame (H k) (modes (H k)).1 (U k) := frame_modes (h k)
  have aux (X : κ → Op ι) :
      (Matrix.blockDiagonal U)ᴴ * Matrix.blockDiagonal X * Matrix.blockDiagonal U =
        Matrix.blockDiagonal fun k => (U k)ᴴ * X k * U k := by
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
  have hv : Frame (Matrix.blockDiagonal H) (fun i : ι × κ => (modes (H i.2)).1 i.1)
      (Matrix.blockDiagonal U) := by
    constructor
    · rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,
        show (fun k => (U k)ᴴ * U k) = 1 from funext fun k => (h0 k).left,
        Matrix.blockDiagonal_one]
    · rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,
        show (fun k => U k * (U k)ᴴ) = 1 from funext fun k => (h0 k).right,
        Matrix.blockDiagonal_one]
    · rw [aux,show (fun k => (U k)ᴴ * H k * U k) = fun k => energy (modes (H k)).1 from
        funext fun k => (h0 k).diag]
      unfold energy
      rw [Matrix.blockDiagonal_diagonal]
  have hs := hv.same (herm_mix h) (Matrix.blockDiagonal P) β f
  rw [aux P] at hs
  exact hs

omit [Fintype ι] [Fintype κ] in
lemma plus_kron (A : Op ι) (B : Op κ) :
    plusJ A B = A ⊗ₖ (1 : Op κ) + (1 : Op ι) ⊗ₖ B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [plusJ,Matrix.one_apply]

omit [Fintype ι] [Fintype κ] in
lemma plus_herm {A : Op ι} {B : Op κ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (plusJ A B).IsHermitian := by
  rw [Matrix.IsHermitian,plus_kron,Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.conjTranspose_one,ha.eq,hb.eq]

omit [Fintype ι] [Fintype κ] in
lemma plus_energy (E : ι → ℝ) (D : κ → ℝ) :
    plusJ (energy E) (energy D) = energy (plusE E D) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : i = j <;> by_cases g : k = l <;>
    simp [plusE,plusJ,energy,Matrix.diagonal_apply,h,g]

lemma table_sum {H : Op ι} {D : Op κ} (h : H.IsHermitian) (d : D.IsHermitian) (P : Op ι)
    (Q : Op κ) (β : ℝ) (f : ℝ → ℝ) :
    let B := table (plusJ H D) (plusJ P Q)
    let Y := (table H P).sum (table D Q)
    Z β B.E = Z β Y.E ∧ B.opt β f = Y.opt β f := by
  let U := (modes H).2
  let V := (modes D).2
  have h1 : Frame H (modes H).1 U := frame_modes h
  have h2 : Frame D (modes D).1 V := frame_modes d
  have aux (X : Op ι) (Y : Op κ) :
      (U ⊗ₖ V)ᴴ * plusJ X Y * (U ⊗ₖ V) = plusJ (Uᴴ * X * U) (Vᴴ * Y * V) := by
    rw [plus_kron,Matrix.conjTranspose_kronecker,Matrix.mul_add,Matrix.add_mul,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one,Matrix.mul_one,h1.left,h2.left,plus_kron]
  have hu : Frame (plusJ H D) (plusE (modes H).1 (modes D).1) (U ⊗ₖ V) := by
    constructor
    · rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h1.left,h2.left,
        Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h1.right,h2.right,
        Matrix.one_kronecker_one]
    · rw [aux,h1.diag,h2.diag,plus_energy]
  have hs := hu.same (plus_herm h d) (plusJ P Q) β f
  rw [aux] at hs
  exact hs

end Thermal
