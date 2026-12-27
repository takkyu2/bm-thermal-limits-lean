module

public import Thermal.Fock

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ}
abbrev OneOp (L : ℕ) := Op (SpinBits L)

def colors (L : ℕ) : Row L ≃ (Color → SpinBits L) where
  toFun x c i := x i c
  invFun f i c := f c i
  left_inv _ := rfl
  right_inv _ := rfl

def bundle (A : Color → OneOp L) : Op (Row L) :=
  Matrix.of fun x y => ∏ c, A c (colors L x c) (colors L y c)

lemma bundle_apply (A : Color → OneOp L) (x y : Row L) :
    bundle A x y = ∏ c, A c (colors L x c) (colors L y c) := rfl

lemma bundle_mul (A B : Color → OneOp L) :
    bundle A * bundle B = bundle (fun c => A c * B c) := by
  ext x y
  simp only [Matrix.mul_apply,bundle_apply,← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (κ := fun _ : Color => SpinBits L)]
  rw [← Equiv.sum_comp (colors L)]

lemma bundle_adj (A : Color → OneOp L) : (bundle A)ᴴ = bundle fun c => (A c)ᴴ := by
  ext x y
  simp [bundle_apply,Matrix.conjTranspose_apply]

lemma bundle_tr (A : Color → OneOp L) : (bundle A).trace = ∏ c, (A c).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,bundle_apply]
  rw [Fintype.prod_sum (κ := fun _ : Color => SpinBits L)]
  rw [← Equiv.sum_comp (colors L)]

lemma bundle_one : bundle (fun _ => (1:OneOp L)) = 1 := by
  ext x y
  simp only [bundle_apply,Matrix.one_apply,Finset.prod_boole,Finset.mem_univ,forall_true_left]
  simp only [← funext_iff,(colors L).injective.eq_iff]

def slot (c : Color) : OneOp L →ₗ[ℂ] Op (Row L) where
  toFun A := Matrix.of fun x y =>
    if ∀ d, d ≠ c → colors L x d = colors L y d then A (colors L x c) (colors L y c) else 0
  map_add' A B := by ext x y; simp only [Matrix.of_apply,Matrix.add_apply]; split <;> simp
  map_smul' a A := by ext x y; simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]; split <;> simp

lemma slot_eq (c : Color) (A : OneOp L) :
    slot c A = bundle (fun d => if d = c then A else 1) := by
  ext x y
  rw [bundle_apply]
  change (if ∀ d, d ≠ c → colors L x d = colors L y d then A (colors L x c) (colors L y c) else 0) = _
  by_cases h : ∀ d, d ≠ c → colors L x d = colors L y d
  · rw [Finset.prod_eq_single c]
    · rw [ite_eq_left h,ite_eq_left rfl]
    · intro d _ hd
      rw [ite_eq_right hd,Matrix.one_apply,h d hd,ite_eq_left rfl]
    · simp
  · obtain ⟨d,hd⟩ := not_forall.mp h
    obtain ⟨hne,hxy⟩ := not_imp.mp hd
    rw [Finset.prod_eq_zero (Finset.mem_univ d) (by
      rw [ite_eq_right hne,Matrix.one_apply,ite_eq_right hxy])]
    rw [ite_eq_right h]

lemma slot_one (c : Color) : slot c (1:OneOp L) = 1 := by
  simp [slot_eq,bundle_one]
lemma slot_mul (c : Color) (A B : OneOp L) :
    slot c (A * B) = slot c A * slot c B := by
  simp only [slot_eq,bundle_mul]
  congr 1
  funext d
  by_cases h : d = c <;> simp [h]
lemma slot_adj (c : Color) (A : OneOp L) :
    slot c Aᴴ = (slot c A)ᴴ := by
  simp only [slot_eq,bundle_adj]
  congr 1
  funext d
  by_cases h : d = c <;> simp [h]
lemma slot_comm {c d : Color} (h : c ≠ d) (A B : OneOp L) :
    slot c A * slot d B = slot d B * slot c A := by
  simp only [slot_eq,bundle_mul]
  congr 1
  funext i
  by_cases hi : i = c
  · simp [hi,h]
  simp [hi]
lemma bundle_line {A : Color → OneOp L} (ha : ∀ c, Line (A c)) : Line (bundle A) := by
  constructor
  · simp only [bundle_adj,fun c => (ha c).herm]
  · simp only [bundle_mul,fun c => (ha c).sq]
  · simp [bundle_tr,fun c => (ha c).tr]

end Thermal
