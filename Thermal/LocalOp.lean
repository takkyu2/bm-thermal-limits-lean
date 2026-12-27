module

public import Thermal.Nest

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

namespace Scene

def Local (A : Ops) := ∃ B, Poly B ∧ ∀ᶠ s in cold, A s = B s

namespace Local
variable {A B : Ops}
lemma mk (h : Poly A) : Local A := ⟨A,h,Eventually.of_forall fun _ => rfl⟩
lemma congr (h : Local A) (he : ∀ᶠ s in cold, A s = B s) : Local B := by
  obtain ⟨D,hD,h⟩ := h
  refine ⟨D,hD,?_⟩
  filter_upwards [he,h] with s hs ht
  exact hs.symm.trans ht
lemma settles (h : Local A) : Settles (fun s => s.state.ev (A s)) := by
  obtain ⟨B,hB,h⟩ := h
  apply hB.converge.congr
  filter_upwards [h] with s hs
  exact congrArg _ hs.symm
lemma mul (h : Local A) (g : Local B) : Local fun s => A s * B s := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨_,hC.mul hD,?_⟩
  filter_upwards [h,g] with s hs gs
  rw [hs,gs]
lemma smul (c : ℂ) (h : Local A) : Local fun s => c • A s := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨_,hB.smul c,?_⟩
  filter_upwards [h] with s hs
  rw [hs]
lemma add (h : Local A) (g : Local B) : Local fun s => A s + B s := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨_,hC.add hD,?_⟩
  filter_upwards [h,g] with s hs gs
  rw [hs,gs]
lemma sub (h : Local A) (g : Local B) : Local fun s => A s - B s := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using h.add (g.smul (-1))
lemma sum {α : Type} (t : Finset α) (F : α → Ops) (h : ∀ i ∈ t, Local (F i)) :
    Local fun s => ∑ i ∈ t, F i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using mk Poly.zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma center (z : ℂ) : Local (fun _ => z • 1) := mk (Poly.smul z Poly.one)

end Local

open scoped Fin.CommRing
@[simp] lemma loc_zero (s : Scene) : s.loc 0 = s.origin := shift_zero _
lemma loc_next (s : Scene) (q : ℤ) : s.loc (q+1) = s.loc q + 1 := by simp [loc]

lemma no_seam (q : ℤ) : ∀ᶠ s in cold, (s.loc q).val + 1 ≠ s.len := by
  filter_upwards [clean (q+1)] with s h
  intro he
  exact h.1 ((s.loc_next _).trans (site_end _ he))

lemma offsets (r : ℕ) (f : (s : Scene) → Fin s.len → Op (Row s.len)) :
    ∀ᶠ s in cold, ∑ j ∈ around s.origin r, f s j = ∑ q ∈ radius r, f s (s.loc q) := by
  filter_upwards [(eventually_all_finset (radius r)).mpr fun q _ => coord q] with s hs
  apply Finset.sum_image
  intro p hp q hq he
  have a := hs p hp
  have b := hs q hq
  change s.loc p = s.loc q at he
  rw [he] at a
  omega

lemma local_Z (q : ℤ) (c : Color) :
    Local fun s => (strand s.len c).Z (s.loc q) := by
  apply (Local.mk (Poly.smul (-Complex.I)
    ((Poly.letter ⟨c,q,false⟩).mul (Poly.letter ⟨c,q,true⟩)))).congr
  exact Eventually.of_forall fun s => by
    simp [majorOp,ix,halfM,Wire.χpair,smul_smul]

lemma local_bond (q : ℤ) (c : Color) :
    Local fun s => (strand s.len c).bond (s.loc q) := by
  apply (Local.mk (Poly.smul (-Complex.I)
    ((Poly.letter ⟨c,q,true⟩).mul (Poly.letter ⟨c,q+1,false⟩)))).congr
  filter_upwards [no_seam q] with s h
  have he := (strand s.len c).link 1 (s.loc q)
  simp [Wire.jump,Wire.seam,h,stepSign,odd_next] at he
  simp only [majorOp,ix,halfM,loc_next,Bool.false_eq_true,ite_false,ite_true,neg_smul,he,neg_neg]

lemma local_drive (q : ℤ) : Local fun s => drive (s.loc q) := by
  simp only [drive,← strand_Z]
  exact Local.sum _ (fun c s => (strand s.len c).Z (s.loc q)) fun c _ => local_Z q c

lemma local_gate (μ : ℝ) (q : ℤ) :
    Local fun s => gate μ s.a s.twistEnd (s.loc q) := by
  have h := Local.sum Finset.univ (fun c s => (strand s.len c).bond (s.loc q))
    (fun c _ => local_bond q c)
  apply (((Local.center ((-μ:ℝ):ℂ)).sub h).sub (local_drive q)).congr
  filter_upwards [clean q,clean (q+1),no_seam q] with s h₁ h₂ h₃
  rw [loc_next] at h₂
  rw [gate_good μ _ h₁.2 h₂.2]
  simp [seamJ,h₃]

end Scene

end Thermal
