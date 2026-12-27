module

public import Thermal.Phase

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

abbrev Bit := Bool × Spin
abbrev Label (L : ℕ) := Fin L → Bit
variable {L : ℕ}

def combine (a : Cuts L) (b : Row L) : Label L := fun i => (a i,b i)
def bad (z : Label L) : Cuts L := fun i => (z i).1
def hold (z : Label L) (x : Row L) : Row L := fun i => if bad z i then (z i).2 else x i
def heldH [NeZero L] (μ : ℝ) (z : Label L) :=
  energy (fun x => potential μ (bad z) (hold z x)) - quantum (bad z)
def heldP (z : Label L) :=
  energy (fun x => scalarP (bad z) 1 (hold z x))
def held [NeZero L] (μ : ℝ) (z : Label L) := table (heldH μ z) (heldP z)

lemma held_herm [NeZero L] (μ : ℝ) (z : Label L) : (heldH μ z).IsHermitian :=
  (herm_energy _).sub (quantum_herm _)

def exch (a : Cuts L) : Row L × Row L ≃ Row L × Row L :=
  let g (p : Row L × Row L) :=
    (hold (combine a p.2) p.1,hold (combine a p.1) p.2)
  have h : Function.Involutive g := by
    rintro ⟨x,b⟩
    apply Prod.ext <;> funext i <;> by_cases hi : a i <;> simp [g,hold,bad,combine,hi]
  ⟨g,g,h,h⟩

lemma exch_energy (a : Cuts L) (E : Row L → ℝ) :
    (Matrix.blockDiagonal (fun _ : Row L => energy E)).submatrix (exch a) (exch a) =
      Matrix.blockDiagonal fun b => energy (fun x => E (hold (combine a b) x)) := by
  unfold energy
  rw [Matrix.blockDiagonal_diagonal,Matrix.submatrix_diagonal_equiv,Matrix.blockDiagonal_diagonal]
  rfl

lemma exch_apply (a : Cuts L) (p : Row L × Row L) : exch a p =
    (hold (combine a p.2) p.1,hold (combine a p.1) p.2) := rfl

lemma exch_toggle (a : Cuts L) (i : Fin L) (h : a i = false) (c : Color) (y : Row L × Row L) :
    exch a (toggle i c y.1,y.2) = (toggle i c (exch a y).1,(exch a y).2) := by
  apply Prod.ext <;> funext j <;> by_cases he : j = i <;>
    simp [exch_apply,hold,bad,combine,toggle,he,h] <;> rfl

lemma exch_perm (a : Cuts L) (i : Fin L) (h : a i = false) (c : Color) (x y : Row L × Row L) :
    (if (exch a x).2 = (exch a y).2 then permOp (toggle i c) (exch a x).1 (exch a y).1 else 0) =
      if x.2 = y.2 then permOp (toggle i c) x.1 y.1 else 0 := by
  have he : (exch a x).2 = (exch a y).2 ∧ (exch a x).1 = toggle i c (exch a y).1 ↔
      x.2 = y.2 ∧ x.1 = toggle i c y.1 := by
    have he := (exch a).injective.eq_iff (a := x) (b := (toggle i c y.1,y.2))
    simp only [exch_toggle a i h,Prod.ext_iff] at he
    exact and_comm.trans (he.trans and_comm)
  simp only [permOp,Matrix.of_apply,← ite_and,he]

lemma apply_sum_cut {ι : Type} [Fintype ι] (p : Prop) [Decidable p] (f : ι → ℂ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases h : p <;> simp [h]

lemma exch_quantum (a : Cuts L) :
    (Matrix.blockDiagonal (fun _ : Row L => quantum a)).submatrix (exch a) (exch a) =
      Matrix.blockDiagonal fun _ : Row L => quantum a := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.blockDiagonal_apply,quantum,Matrix.sum_apply,
    apply_sum_cut]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : a i
  · simp only [Bool.false_eq_true,ite_false,drive,Matrix.sum_apply,apply_sum_cut]
    exact Finset.sum_congr rfl fun c _ => exch_perm a i h c x y
  · simp

lemma block_sub {ι κ : Type} [DecidableEq κ] (A B : κ → Op ι) :
    (Matrix.blockDiagonal fun k => A k - B k) =
      Matrix.blockDiagonal A - Matrix.blockDiagonal B :=
  Matrix.blockDiagonal_sub A B

lemma exch_H [NeZero L] (μ : ℝ) (a : Cuts L) :
    (Matrix.blockDiagonal (fun _ : Row L => ringH μ a)).submatrix (exch a) (exch a) =
      Matrix.blockDiagonal fun b => heldH μ (combine a b) := by
  unfold ringH heldH
  have hs (X Y : Op (Row L × Row L)) :
      (X-Y).submatrix (exch a) (exch a) = X.submatrix (exch a) (exch a) -
      Y.submatrix (exch a) (exch a) := rfl
  rw [block_sub,block_sub,hs,exch_energy,exch_quantum]
  rfl

lemma exch_P (a : Cuts L) :
    (Matrix.blockDiagonal (fun _ : Row L => ringP a)).submatrix (exch a) (exch a) =
      Matrix.blockDiagonal fun b => heldP (combine a b) := exch_energy a (scalarP a 1)

end Thermal
