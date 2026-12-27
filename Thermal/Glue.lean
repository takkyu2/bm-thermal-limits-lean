module

public import Thermal.Cyclic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {L l : ℕ} [NeZero L] {i : Fin L} {z : Label L}

abbrev Rest (i : Fin L) (l : ℕ) := {j // j ∉ segmentSites i l} → Spin

def inner (i : Fin L) (l : ℕ) (k : Fin l) : Fin L := step i (k.val+1)

lemma inner_inj (i : Fin L) (hl : l < L) : Function.Injective (inner i l) := by
  intro k n he
  exact Fin.ext (Nat.succ.inj
    (run_step_inj i (show k.val+1 < L by omega) (show n.val+1 < L by omega) he))

lemma inner_mem (i : Fin L) (l : ℕ) (k : Fin l) : inner i l k ∈ segmentSites i l :=
  mem_arc.mpr ⟨k.val,k.isLt,rfl⟩

lemma arc_sum {α : Type} [AddCommMonoid α] (i : Fin L) (hl : l < L) (f : Fin L → α) :
    ∑ j ∈ segmentSites i l, f j = ∑ k : Fin l, f (inner i l k) := by
  symm
  refine Finset.sum_bij (fun k _ => inner i l k) (fun k _ => inner_mem _ _ _)
    (fun _ _ _ _ he => inner_inj i hl he) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_arc.mp hj
  exact ⟨⟨k,hk⟩,Finset.mem_univ _,rfl⟩

lemma rest_sum {α : Type} [AddCommMonoid α] (i : Fin L) (l : ℕ) (f : Fin L → α) :
    ∑ j ∈ (segmentSites i l)ᶜ, f j = ∑ k : {j // j ∉ segmentSites i l}, f k :=
  Finset.sum_subtype _ (fun _ => Finset.mem_compl) f

def cut (i : Fin L) (l : ℕ) (x : Row L) : Row l × Rest i l :=
  (fun k => x (inner i l k),fun j => x j.val)

lemma cut_inj (i : Fin L) (l : ℕ) : Function.Injective (cut i l) := by
  intro x y h
  funext j
  by_cases hj : j ∈ segmentSites i l
  · obtain ⟨k,hk,rfl⟩ := mem_arc.mp hj
    exact congrFun (congrArg Prod.fst h) ⟨k,hk⟩
  · exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩

def glue (i : Fin L) (hl : l < L) : Row l × Rest i l ≃ Row L :=
  (Equiv.ofBijective (cut i l) ⟨cut_inj i l,by
    rintro ⟨x,y⟩
    let g (j : Fin L) : Spin := if h : j ∈ segmentSites i l then fun _ => false else y ⟨j,h⟩
    refine ⟨Function.extend (inner i l) x g,?_⟩
    apply Prod.ext
    · funext k
      exact (inner_inj i hl).extend_apply _ _ _
    · funext j
      have hv : ¬∃ k, inner i l k = j.val := by
        rintro ⟨k,h⟩
        exact j.property (h ▸ inner_mem i l k)
      change Function.extend (inner i l) x g j.val = y j
      rw [Function.extend_apply' _ _ _ hv]
      simp [g,j.property]⟩).symm

lemma glue_cut (i : Fin L) (hl : l < L) (u : Row l × Rest i l) :
    cut i l (glue i hl u) = u := (glue i hl).symm_apply_apply u
lemma glue_in (i : Fin L) (hl : l < L) (u : Row l × Rest i l) (k : Fin l) :
    glue i hl u (inner i l k) = u.1 k :=
  congrFun (congrArg Prod.fst (glue_cut i hl u)) k
lemma glue_out (i : Fin L) (hl : l < L) (u : Row l × Rest i l) (j : Fin L)
    (hj : j ∉ segmentSites i l) : glue i hl u j = u.2 ⟨j,hj⟩ :=
  congrFun (congrArg Prod.snd (glue_cut i hl u)) ⟨j,hj⟩

def remToggle {i : Fin L} {l : ℕ} (j : {j // j ∉ segmentSites i l}) (c : Color)
    (y : Rest i l) : Rest i l := fun k => if k = j then changeSpin (y k) c else y k

lemma cut_inside (i : Fin L) (hl : l < L) (k : Fin l) (c : Color) (x : Row L) :
    cut i l (toggle (inner i l k) c x) = (toggle k c (cut i l x).1,(cut i l x).2) := by
  apply Prod.ext
  · funext m
    simp [cut,toggle,(inner_inj i hl).eq_iff]
  · funext j
    have h : j.val ≠ inner i l k := fun he => j.property (he.symm ▸ inner_mem i l k)
    simp [cut,toggle,h]

lemma cut_outside (i : Fin L) (l : ℕ) (j : {j // j ∉ segmentSites i l}) (c : Color) (x : Row L) :
    cut i l (toggle j.val c x) = ((cut i l x).1,remToggle j c (cut i l x).2) := by
  apply Prod.ext
  · funext m
    have h : inner i l m ≠ j.val := fun he => j.property (he ▸ inner_mem i l m)
    simp [cut,toggle,h]
  · funext k
    simp [cut,toggle,remToggle,Subtype.ext_iff]

end Thermal
