module

public import Thermal.Wick

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

namespace Scene

def Settles (f : Scene → ℂ) := ∃ z, Tendsto f cold (𝓝 z)
lemma Settles.add {f g} (h : Settles f) (k : Settles g) : Settles (fun s => f s + g s) := by
  obtain ⟨z,h⟩ := h
  obtain ⟨w,k⟩ := k
  exact ⟨_,h.add k⟩
lemma Settles.mul {f g} (h : Settles f) (k : Settles g) : Settles (fun s => f s * g s) := by
  obtain ⟨z,h⟩ := h
  obtain ⟨w,k⟩ := k
  exact ⟨_,h.mul k⟩
lemma Settles.const (z : ℂ) : Settles (fun _ => z) := ⟨_,tendsto_const_nhds⟩
lemma Settles.congr {f g} (h : Settles f) (he : ∀ᶠ s in cold, f s = g s) :
    Settles g := h.imp fun _ hf => hf.congr' he

lemma slide (m : Letter) (N : ℕ)
    (ih : ∀ l : List Letter, l.length ≤ N → Settles fun s => s.state.ev (s.valOp l))
    (l r : List Letter) (hl : l.length+r.length ≤ N) :
    Settles fun s => s.state.ev (s.valOp l * s.annih m * s.valOp r) := by
  induction r generalizing l with
  | nil =>
    simpa only [nil,Matrix.mul_one] using (show Settles
      (fun s => s.state.ev (s.valOp l * s.annih m)) from
        ⟨0,omit_right m (fun s => s.valOp l) (fun s => s.val_norm _)⟩)
  | cons n r step =>
    have h : Settles fun s => s.state.ev (s.valOp l * s.valOp r) := by
      simpa only [append] using ih (l++r) (by simp at hl ⊢; omega)
    have ht := step (l++[n]) (by simp at hl ⊢; omega)
    have hp : Settles (pair m n) := ⟨_,pair_limit _ _⟩
    by_cases he : m.c = n.c
    · apply ((hp.mul h).add ((Settles.const (-1)).mul ht)).congr
      refine Eventually.of_forall fun s => ?_
      rw [cons,Matrix.mul_assoc (s.valOp l) (s.annih m),← Matrix.mul_assoc (s.annih m),exchange]
      simp [he,signB,append,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
    · apply ht.congr
      refine Eventually.of_forall fun s => ?_
      rw [cons,Matrix.mul_assoc (s.valOp l) (s.annih m),← Matrix.mul_assoc (s.annih m),exchange]
      simp [he,signB,append,Matrix.mul_assoc]

lemma normal (l : List Letter) : Settles fun s => s.state.ev (s.valOp l) := by
  suffices h : ∀ N : ℕ, ∀ l : List Letter, l.length ≤ N →
      Settles fun s => s.state.ev (s.valOp l) from h _ _ le_rfl
  intro N
  induction N with
  | zero =>
    intro l hl
    have h : l = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [h] using Settles.const 1
  | succ N ih =>
    rintro (_|⟨m,l⟩) hl
    · simpa using Settles.const 1
    have hr := slide m N ih [] l (by simp_all only [List.length_cons,List.length_nil]; omega)
    have ht : Settles (fun s => s.state.ev ((s.annih m)ᴴ * s.valOp l)) :=
      ⟨0,omit_left m (fun s => s.valOp l) (fun s => s.val_norm _)⟩
    apply (hr.add ht).congr
    refine Eventually.of_forall fun s => ?_
    rw [nil,Matrix.one_mul,← map_add,← Matrix.add_mul,cons,majorOp,annih,← Wire.decompose]

inductive Poly : Ops → Prop
  | one : Poly (fun _ => 1)
  | add {A B : Ops} : Poly A → Poly B → Poly (fun s => A s + B s)
  | smul (c : ℂ) {A : Ops} : Poly A → Poly (fun s => c • A s)
  | join (m : Letter) {A : Ops} : Poly A → Poly (fun s => s.majorOp m * A s)

namespace Poly
variable {A B : Ops}

lemma zero : Poly (fun _ => 0) := by simpa using smul 0 one
lemma neg (ha : Poly A) : Poly (fun s => -A s) := by simpa using smul (-1) ha
lemma sub (ha : Poly A) (hb : Poly B) : Poly (fun s => A s - B s) := by
  simpa only [sub_eq_add_neg] using add ha hb.neg
lemma letter (m : Letter) : Poly (fun s => s.majorOp m) := by simpa using join m one
lemma mul (ha : Poly A) (hb : Poly B) : Poly fun s => A s * B s := by
  induction ha with
  | one => simpa using hb
  | add _ _ ih ig => simp only [Matrix.add_mul]; exact ih.add ig
  | smul c _ ih => simp only [Matrix.smul_mul]; exact smul c ih
  | join m _ ih => simpa only [Matrix.mul_assoc] using join m ih
lemma sum {α : Type} (t : Finset α) (F : α → Ops) (h : ∀ i ∈ t, Poly (F i)) :
    Poly fun s => ∑ i ∈ t, F i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [zero]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma converge (ha : Poly A) : Settles (fun s => s.state.ev (A s)) := by
  suffices h : ∀ l : List Letter, Settles fun s => s.state.ev (s.valOp l * A s) by
    simpa using h []
  induction ha with
  | one => intro l; simpa using normal l
  | add _ _ ih ig =>
    intro l
    simp only [Matrix.mul_add,map_add]
    exact (ih l).add (ig l)
  | smul c _ ih =>
    intro l
    simp only [Matrix.mul_smul,map_smul,smul_eq_mul]
    exact (Settles.const c).mul (ih l)
  | join m _ ih =>
    intro l
    simpa [append,Matrix.mul_assoc] using ih (l++[m])
end Poly
end Scene

end Thermal
