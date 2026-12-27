module

public import Thermal.Basic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

abbrev SpinBits (L : ℕ) := Fin L → Bool

def blank (L : ℕ) : SpinBits L := fun _ => false
def every (L : ℕ) : SpinBits L := fun _ => true
def bitAt {L : ℕ} (i : Fin L) : SpinBits L := fun k => decide (k = i)
def toggleSet {L : ℕ} (s t : SpinBits L) : SpinBits L := fun k => s k ^^ t k
def signB (a : Bool) : ℂ := if a then -1 else 1

structure Wire (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℕ) where
  X : Fin L → Op ι
  F : SpinBits L → Op ι
  hx : ∀ i, (X i).IsHermitian
  hf : ∀ s, (F s).IsHermitian
  xx : ∀ i, X i * X i = 1
  xc : ∀ i j, X i * X j = X j * X i
  ff : ∀ s t, F s * F t = F (toggleSet s t)
  f0 : F (blank L) = 1
  fx : ∀ s i, F s * X i = signB (s i) • (X i * F s)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ}

structure Register (ι : Type) (L : ℕ) where
  peek : ι → SpinBits L
  put : SpinBits L → ι → ι
  id : ∀ x, put (blank L) x = x
  mul : ∀ s t x, put s (put t x) = put (toggleSet s t) x
  bit : ∀ s x i, peek (put s x) i = (peek x i ^^ s i)

lemma bits_same (s : SpinBits L) : toggleSet s s = blank L := by
  funext i
  simp [toggleSet,blank]
lemma bits_comm (s t : SpinBits L) : toggleSet s t = toggleSet t s := by
  funext i
  simp [toggleSet,Bool.xor_comm]
lemma bits_assoc (s t u : SpinBits L) :
    toggleSet (toggleSet s t) u = toggleSet s (toggleSet t u) := by
  funext i
  simp [toggleSet]
lemma bits_blank (s : SpinBits L) : toggleSet s (blank L) = s := by
  funext i
  simp [toggleSet,blank]

def Register.wire (r : Register ι L) : Wire ι L where
  X i := energy fun x => sg (r.peek x i)
  F s := permOp (r.put s)
  hx _ := herm_energy _
  hf s := perm_herm (fun x => by rw [r.mul,bits_same,r.id])
  xx i := by
    rw [energy,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext x
    cases h : r.peek x i <;> simp [sg]
  xc i j := by
    simp [energy,Matrix.diagonal_mul_diagonal,mul_comm]
  ff s t := by
    rw [perm_mul]
    exact congrArg permOp (funext (r.mul s t))
  f0 := by
    ext x y
    simp [permOp,r.id,Matrix.one_apply]
  fx s i := by
    ext x y
    rw [energy,Matrix.mul_diagonal,Matrix.smul_apply,Matrix.diagonal_mul]
    by_cases h : x = r.put s y
    · subst x
      rw [r.bit]
      cases r.peek y i <;> cases s i <;> simp [permOp,sg,signB]
    · simp [permOp,h]

def singleReg (L : ℕ) : Register (SpinBits L) L where
  peek x := x
  put s x := toggleSet x s
  id := bits_blank
  mul s t x := by rw [bits_assoc,bits_comm t s]
  bit _ _ _ := rfl

def rowReg (L : ℕ) (c : Color) : Register (Row L) L where
  peek x i := x i c
  put s x i d := if d = c then x i d ^^ s i else x i d
  id x := by funext i d; simp [blank]
  mul s t x := by
    funext i d
    by_cases h : d = c <;> simp [h,toggleSet,Bool.xor_comm,Bool.xor_left_comm]
  bit s x i := by simp

def chain (L : ℕ) := (singleReg L).wire
def strand (L : ℕ) (c : Color) := (rowReg L c).wire

namespace Wire
variable (w : Wire ι L)
def Z (i : Fin L) := w.F (bitAt i)
def parityOp := w.F (every L)

lemma invF (s : SpinBits L) : w.F s * w.F s = 1 := by rw [w.ff,bits_same,w.f0]
lemma fc (s t : SpinBits L) : w.F s * w.F t = w.F t * w.F s := by rw [w.ff,w.ff,bits_comm]
lemma z_square (i : Fin L) : w.Z i * w.Z i = 1 := w.invF _
lemma zp (i : Fin L) : w.Z i * w.parityOp = w.parityOp * w.Z i := w.fc _ _
lemma z_herm (i : Fin L) : (w.Z i).IsHermitian := w.hf _
lemma parity_x (i : Fin L) : w.parityOp * w.X i = -(w.X i * w.parityOp) := by
  simp [parityOp,w.fx,every,signB]
lemma zx (i j : Fin L) : w.Z i * w.X j = if j = i then -(w.X j * w.Z i) else w.X j * w.Z i := by
  by_cases h : j = i <;> simp [Z,w.fx,bitAt,h,signB]
lemma unitX [Nonempty ι] (i : Fin L) : ‖w.X i‖ = 1 :=
  unit_norm (by rw [(w.hx _).eq,w.xx])
lemma unitF [Nonempty ι] (s : SpinBits L) : ‖w.F s‖ = 1 :=
  unit_norm (by rw [(w.hf _).eq,w.invF])
end Wire

lemma strand_X (c : Color) (i : Fin L) :
    (strand L c).X i = energy (fun x : Row L => sg (x i c)) := rfl

lemma strand_Z (c : Color) (i : Fin L) : (strand L c).Z i = permOp (toggle i c) := by
  apply congrArg permOp
  funext x j d
  by_cases h : j = i <;> by_cases g : d = c <;>
    simp [rowReg,bitAt,toggle,changeSpin,h,g]

end Thermal
