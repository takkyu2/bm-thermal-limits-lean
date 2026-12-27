module

public import Thermal.Seam

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

def turn (d : κ → Op ι) (f : κ → Bool) (j : κ) :=
  if f j then (d j)ᴴ else d j
def emptyOp (A : Op ι) := A * Aᴴ
def numOp (A : Op ι) := Aᴴ * A
def ladder (d : κ → Op ι) (l : List κ) := (l.map d).prod
def vacOn (d : κ → Op ι) (l : List κ) := emptyOp (ladder d l)

omit [DecidableEq ι] in
lemma empty_herm (A : Op ι) : (emptyOp A)ᴴ = emptyOp A := by simp [emptyOp]
omit [DecidableEq ι] in
open scoped ComplexOrder in
lemma zero_from_sq (A : Op ι) (h : Aᴴ * A = 0) : A = 0 := by
  exact Matrix.conjTranspose_mul_self_eq_zero.mp h

omit [DecidableEq ι] in
lemma commute_of_anti (A B C : Op ι) (ha : anti A B = 0) (hb : anti A C = 0) :
    A * (B * C) = (B * C) * A := by
  rw [← Matrix.mul_assoc,eq_neg_of_add_eq_zero_left ha,Matrix.neg_mul,Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left hb,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

namespace CAR
variable {d : κ → Op ι} (c : CAR d)
include c

lemma diag (i : κ) : emptyOp (d i) + numOp (d i) = 1 := by
  have h := c.ac i i
  rw [ite_eq_left rfl] at h
  exact h
lemma cross {i j : κ} (h : i ≠ j) : anti (d i) (d j)ᴴ = 0 := by
  rw [c.ac,ite_eq_right h]

lemma cc (i j : κ) : anti (d i)ᴴ (d j)ᴴ = 0 := by
  rw [anti_adj,c.aa,Matrix.conjTranspose_zero]
lemma ca (i j : κ) : anti (d i)ᴴ (d j) = if i = j then 1 else 0 := by
  rw [anti_flip,c.ac]; by_cases h : i = j <;> simp [h,Ne.symm]
lemma rotate (f : κ → Bool) : CAR (turn d f) := by
  constructor
  · intro i j
    by_cases h : i = j
    · subst j; cases hi : f i <;> simp [turn,hi,c.aa,c.cc]
    · cases hi : f i <;> cases hj : f j <;> simp [turn,hi,hj,c.aa,c.cc,c.ac,c.ca,h]
  · intro i j
    by_cases h : i = j
    · subst j; cases hi : f i <;> simp [turn,hi,c.ac,c.ca]
    · cases hi : f i <;> cases hj : f j <;> simp [turn,hi,hj,c.aa,c.cc,c.ac,c.ca,h]

lemma nil (i : κ) : d i * d i = 0 := by
  have h := c.aa i i
  rw [anti,← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)
lemma nil_adj (i : κ) : (d i)ᴴ * (d i)ᴴ = 0 := by
  rw [← Matrix.conjTranspose_mul,c.nil,Matrix.conjTranspose_zero]
lemma absorb (i : κ) : d i * (d i)ᴴ * d i = d i := by
  have h := congrArg (· * d i) (c.diag i)
  simpa [emptyOp,numOp,Matrix.add_mul,Matrix.mul_assoc,c.nil] using h
lemma idem (i : κ) : emptyOp (d i) * emptyOp (d i) = emptyOp (d i) := by
  rw [emptyOp,← Matrix.mul_assoc,c.absorb]
lemma move {i j : κ} (h : i ≠ j) : d i * emptyOp (d j) = emptyOp (d j) * d i :=
  commute_of_anti _ _ _ (c.aa _ _) (c.cross h)
lemma move_adj {i j : κ} (h : i ≠ j) : (d i)ᴴ * emptyOp (d j) = emptyOp (d j) * (d i)ᴴ :=
  commute_of_anti _ _ _ ((anti_flip _ _).trans (c.cross h.symm)) (c.cc _ _)

lemma away {i : κ} {l : List κ} (h : i ∉ l) :
    d i * vacOn d l = vacOn d l * d i := by
  induction l with
  | nil => simp [vacOn,emptyOp,ladder]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    have he : vacOn d (j::l) = d j * vacOn d l * (d j)ᴴ := by
      simp [vacOn,emptyOp,ladder,Matrix.mul_assoc]
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,eq_neg_of_add_eq_zero_left (c.aa i j),
      Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_assoc (d j),ih h.2]
    simp only [Matrix.mul_assoc,eq_neg_of_add_eq_zero_left (c.cross h.1),Matrix.mul_neg,neg_neg]
lemma build {i : κ} {l : List κ} (h : i ∉ l) :
    vacOn d (i::l) = vacOn d l * emptyOp (d i) := by
  have he : vacOn d (i::l) = d i * vacOn d l * (d i)ᴴ := by
    simp [vacOn,emptyOp,ladder,Matrix.mul_assoc]
  rw [he,c.away h,Matrix.mul_assoc,emptyOp]
end CAR

end Thermal
