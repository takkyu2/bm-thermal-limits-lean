module

public import Thermal.Wire

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

abbrev Major (L : ℕ) := Fin (2*L)
variable {L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def siteM (m : Major L) : Fin L := ⟨m.val/2, by omega⟩
def evenM (j : Fin L) : Major L := ⟨2*j.val, by omega⟩
def oddM (j : Fin L) : Major L := ⟨2*j.val+1, by omega⟩
def belowM (m : Major L) : SpinBits L := fun j => decide (2*j.val < m.val)
def axisM (m : Major L) : ℂ := if m.val % 2 = 0 then 1 else Complex.I

@[simp] lemma siteM_even (j : Fin L) : siteM (evenM j) = j := Fin.ext (by simp [siteM,evenM])
@[simp] lemma siteM_odd (j : Fin L) : siteM (oddM j) = j := by
  apply Fin.ext
  simp only [siteM,oddM]
  omega
@[simp] lemma axisM_even (j : Fin L) : axisM (evenM j) = 1 := by simp [axisM,evenM]
@[simp] lemma axisM_odd (j : Fin L) : axisM (oddM j) = Complex.I := by
  simp [axisM,oddM,Nat.add_mod]
lemma major_cases (m : Major L) : ∃ j, m = evenM j ∨ m = oddM j := by
  refine ⟨siteM m,?_⟩
  simp only [Fin.ext_iff,siteM,evenM,oddM]
  omega

lemma major_sum {α : Type} [AddCommMonoid α] (f : Major L → α) :
    ∑ m, f m = ∑ j : Fin L, (f (evenM j) + f (oddM j)) := by
  let e : Fin L × Bool ≃ Major L :=
    { toFun := fun p => if p.2 then oddM p.1 else evenM p.1
      invFun := fun m => (siteM m,decide (m.val % 2 = 1))
      left_inv := by
        rintro ⟨j,b⟩
        cases b <;> simp [siteM_even,siteM_odd] <;> simp [oddM,evenM,Nat.add_mod]
      right_inv := by
        intro m
        obtain ⟨j,rfl|rfl⟩ := major_cases m <;> simp [siteM_even,siteM_odd]
        all_goals simp [oddM,evenM,Nat.add_mod] }
  rw [← Equiv.sum_comp e f,Fintype.sum_prod_type]
  simp [e,add_comm]

namespace Wire
variable (w : Wire ι L)

def χ (m : Major L) : Op ι := axisM m • (w.X (siteM m) * w.F (belowM m))

lemma χeven (j : Fin L) : w.χ (evenM j) = w.X j * w.F (belowM (evenM j)) := by
  simp [χ]
lemma χodd (j : Fin L) : w.χ (oddM j) =
    Complex.I • (w.X j * w.F (belowM (oddM j))) := by simp [χ]

lemma χherm (m : Major L) : (w.χ m)ᴴ = w.χ m := by
  obtain ⟨j,rfl|rfl⟩ := major_cases m
  · rw [w.χeven,Matrix.conjTranspose_mul,(w.hf _).eq,(w.hx _).eq,w.fx]
    simp [belowM,evenM,signB]
  · rw [w.χodd,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,(w.hf _).eq,(w.hx _).eq,w.fx]
    simp [belowM,oddM,signB,smul_neg]

lemma χmul (m n : Major L) :
    w.χ m * w.χ n =
      (axisM m * axisM n * signB (belowM m (siteM n))) •
       (w.X (siteM m) * w.X (siteM n) * w.F (toggleSet (belowM m) (belowM n))) := by
  rw [χ,χ,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc,← Matrix.mul_assoc (w.F _),
    w.fx,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc _ (w.F _),w.ff,
    Matrix.mul_assoc,smul_smul,smul_smul,mul_assoc]

lemma χsq (m : Major L) : w.χ m * w.χ m = 1 := by
  rw [w.χmul,bits_same,w.f0,w.xx,one_mul]
  obtain ⟨j,rfl|rfl⟩ := major_cases m <;> simp [belowM,signB,siteM_even,siteM_odd,
    axisM_even,axisM_odd] <;> simp [evenM,oddM]

lemma χanti_lt {m n : Major L} (h : m < n) : w.χ m * w.χ n = -(w.χ n * w.χ m) := by
  have h₁ : belowM m (siteM n) = false := by
    unfold belowM; apply decide_eq_false; simp only [siteM]; change m.val < n.val at h; omega
  have h₂ : belowM n (siteM m) = true := by
    unfold belowM; apply decide_eq_true; simp only [siteM]; change m.val < n.val at h; omega
  rw [w.χmul,w.χmul,bits_comm,h₁,h₂,w.xc,mul_comm (axisM m)]
  simp [signB]

lemma χCAR (m n : Major L) :
    w.χ m * w.χ n + w.χ n * w.χ m = if m = n then 2 else 0 := by
  rcases lt_trichotomy m n with h | rfl | h
  · rw [ite_eq_right h.ne,w.χanti_lt h,neg_add_cancel]
  · rw [ite_eq_left rfl,w.χsq,one_add_one_eq_two]
  · rw [ite_eq_right h.ne',w.χanti_lt h,add_neg_cancel]

lemma χnorm [Nonempty ι] (m : Major L) : ‖w.χ m‖ = 1 :=
  unit_norm (by rw [w.χherm,w.χsq])

lemma χpair (j : Fin L) : w.χ (evenM j) * w.χ (oddM j) = Complex.I • w.Z j := by
  have hh : toggleSet (belowM (evenM j)) (belowM (oddM j)) = bitAt j := by
    funext i
    simp only [toggleSet,belowM,evenM,oddM,bitAt,Fin.ext_iff]
    rcases lt_trichotomy i.val j.val with h | h | h
    · simp [show 2 * i.val < 2 * j.val by omega,show 2 * i.val < 2 * j.val + 1 by omega,h.ne]
    · simp [h]
    · simp [show ¬ 2 * i.val < 2 * j.val by omega,show ¬ 2 * i.val < 2 * j.val + 1 by omega,h.ne']
  rw [w.χmul,hh,siteM_even,siteM_odd,w.xx,one_mul,axisM_even,axisM_odd]
  simp [belowM,evenM,signB,Z]

end Wire

end Thermal
