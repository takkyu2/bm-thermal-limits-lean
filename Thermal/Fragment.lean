module

public import Thermal.Glue

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {L l : ℕ} [NeZero L] {i : Fin L} {z : Label L}

def pad (a b : Spin) (x : Row l) : ℕ → Bit
  | 0 => (true,a)
  | k+1 => if h : k < l then (false,x ⟨k,h⟩) else (true,b)
def cellV (μ : ℝ) (r s : Bit) := localV μ r.1 r.2 - pairX r.1 s.1 r.2 s.2
def segV (μ : ℝ) (a b : Spin) (x : Row l) :=
  ∑ k ∈ Finset.range (l+1), cellV μ (pad a b x k) (pad a b x (k+1))
def segH (μ : ℝ) (a b : Spin) (l : ℕ) :=
  energy (segV (l := l) μ a b) - quantum (fun _ => false)
def segP (l : ℕ) := ringP (L := l) fun _ => false
def fragment (μ : ℝ) (a b : Spin) (l : ℕ) := table (segH μ a b l) (segP l)
def wallLeft (z : Label L) (i : Fin L) := (z i).2
def wallRight (z : Label L) (i : Fin L) (l : ℕ) := (z (step i (l+1))).2

lemma seg_herm (μ : ℝ) (a b : Spin) (l : ℕ) : (segH μ a b l).IsHermitian :=
  (herm_energy _).sub (quantum_herm _)

def arcPlus (i : Fin L) (l : ℕ) := (Finset.range (l+1)).image (step i)
lemma Run.pad_eq (h : Run z i l) (u : Row l × Rest i l) (n : ℕ) (hn : n ≤ l+1) :
    (bad z (step i n),hold z (glue i h.short u) (step i n)) =
      pad (wallLeft z i) (wallRight z i l) u.1 n := by
  cases n with
  | zero => simp [step_zero,hold,h.left,pad,wallLeft]
  | succ k =>
    by_cases hk : k < l
    · simp only [pad,h.good k hk,hold,Bool.false_eq_true,ite_false,dite_eq_left hk]
      exact congrArg (Prod.mk false) (glue_in i h.short u ⟨k,hk⟩)
    · have he : k = l := by omega
      subst k
      simp [pad,hold,h.right,wallRight]

lemma Run.bond_eq (h : Run z i l) (μ : ℝ) (u : Row l × Rest i l)
    (n : ℕ) (hn : n < l+1) :
    bondV μ z (glue i h.short u) (step i n) =
      cellV μ (pad (wallLeft z i) (wallRight z i l) u.1 n)
        (pad (wallLeft z i) (wallRight z i l) u.1 (n+1)) := by
  rw [← h.pad_eq u n hn.le,← h.pad_eq u (n+1) hn,step_succ]
  rfl

lemma Run.arc_part (h : Run z i l) (μ : ℝ) (u : Row l × Rest i l) :
    ∑ j ∈ arcPlus i l, bondV μ z (glue i h.short u) j =
      segV μ (wallLeft z i) (wallRight z i l) u.1 := by
  have hi : Set.InjOn (step i) (↑(Finset.range (l+1)) : Set ℕ) := by
    intro x hx y hy he
    exact run_step_inj i (lt_of_lt_of_le (Finset.mem_range.mp hx) h.short)
      (lt_of_lt_of_le (Finset.mem_range.mp hy) h.short) he
  rw [arcPlus,Finset.sum_image hi]
  exact Finset.sum_congr rfl fun n hn => h.bond_eq μ u n (Finset.mem_range.mp hn)

lemma arc_ext {j : Fin L} (hj : j ∉ arcPlus i l) : j ∉ segmentSites i l ∧ j+1 ∉ segmentSites i l := by
  constructor
  · intro he
    obtain ⟨k,hk,rfl⟩ := mem_arc.mp he
    exact hj (Finset.mem_image.mpr ⟨k+1,Finset.mem_range.mpr (by omega),rfl⟩)
  · intro he
    obtain ⟨k,hk,he⟩ := mem_arc.mp he
    rw [step_succ] at he
    exact hj (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),add_right_cancel he⟩)

def emptyRow (l : ℕ) : Row l := fun _ _ => false
def remV (μ : ℝ) (z : Label L) (i : Fin L) (hl : l < L) (y : Rest i l) :=
  ∑ j ∈ (arcPlus i l)ᶜ, bondV μ z (glue i hl (emptyRow l,y)) j

lemma Run.val_eq (h : Run z i l) (μ : ℝ) (u : Row l × Rest i l) :
    potential μ (bad z) (hold z (glue i h.short u)) =
      segV μ (wallLeft z i) (wallRight z i l) u.1 + remV μ z i h.short u.2 := by
  change (∑ j, bondV μ z (glue i h.short u) j) = _
  rw [← Finset.sum_add_sum_compl (arcPlus i l),h.arc_part]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1,h2⟩ := arc_ext (Finset.mem_compl.mp hj)
  simp only [bondV,hold,glue_out i h.short _ j h1,glue_out i h.short _ (j+1) h2]

end Thermal
