module

public import Thermal.Statement

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

def readEdge (e : Edge) : Bool × Spin :=
  let (l,r,b,c,d) := e
  (l == r, ![if l = r then r else !(r ^^ b ^^ c ^^ d), b, c, d])

private lemma flip_xor (r b c d : Bool) : !(!(r ^^ b ^^ c ^^ d) ^^ b ^^ c ^^ d) = r := by
  revert r b c d
  decide

def edgeEquiv : Bool × Spin ≃ Edge where
  toFun z := physical z.1 z.2
  invFun := readEdge
  left_inv := by
    rintro ⟨a,s⟩
    apply Prod.ext
    · cases a <;> simp [physical,readEdge]
    · funext i
      cases a <;> fin_cases i <;> simp [physical,readEdge,parity]
      simpa using flip_xor (s 0) (s 1) (s 2) (s 3)
  right_inv := by
    rintro ⟨l,r,b,c,d⟩
    cases l <;> cases r <;> simp [physical,readEdge,parity] <;> revert b c d <;> decide

lemma physical_charge (a : Bool) (s : Spin) :
    charge a s = occ (physical a s).1 + rightN a s := by
  cases a
  · simp only [charge,rightN,physical,ite_false,Bool.false_eq_true]
    cases parity s <;> norm_num [occ]
  · simp only [charge,rightN,physical,ite_true]
    cases s 0 <;> norm_num [sg,occ]

lemma physical_cost (μ : ℝ) (a : Bool) (s : Spin) :
    localV μ a s = 10 * (charge a s - 1)^2 - μ * charge a s := by
  cases a <;> cases h : s 0 <;> norm_num [localV,charge,sg,h]

lemma parity_sg (s : Spin) : sg (parity s) = ∏ c, sg (s c) := by
  rw [Fin.prod_univ_four, parity]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> norm_num [sg]

lemma right_good (s : Spin) :
    rightN false s = (1 + ∏ c, sg (s c)) / 2 := by
  rw [← parity_sg]
  simp only [rightN,physical,Bool.false_eq_true,ite_false]
  cases parity s <;> norm_num [sg,occ]

lemma first_order (a : Bool) (s : Spin) :
    orderX a s 0 =
      (rightN a s - occ (physical a s).1) * sg (s 1) * sg (s 2) * sg (s 3) := by
  cases a
  · have hp := physical_charge false s
    rw [charge,ite_eq_right (by decide)] at hp
    rw [show occ (physical false s).1 = 1 - rightN false s by linarith, right_good,
      Fin.prod_univ_four]
    simp only [orderX,Bool.false_eq_true,false_and,ite_false]
    cases s 1 <;> cases s 2 <;> cases s 3 <;> norm_num [sg] <;> ring
  · simp [orderX,rightN,physical]

lemma parity_flip (s : Spin) (c : Color) :
    parity (changeSpin s c) = !parity s := by
  fin_cases c <;> simp [parity,changeSpin]

lemma physical_hop (s : Spin) (c : Color) :
    physical false (changeSpin s c) =
      ((physical false s).2.1,(physical false s).1,
       if c = 1 then !s 1 else s 1, if c = 2 then !s 2 else s 2,
       if c = 3 then !s 3 else s 3) := by
  simp [physical,parity_flip,changeSpin,eq_comm]

lemma right_jump (s : Spin) (c : Color) :
    rightN false (changeSpin s c) - rightN false s = -sg (parity s) := by
  simp only [rightN,physical,Bool.false_eq_true,ite_false,parity_flip]
  cases parity s <;> norm_num [sg,occ]

end Thermal
