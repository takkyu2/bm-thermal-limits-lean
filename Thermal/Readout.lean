module

public import Thermal.Boundary

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {L l : ℕ} [NeZero L] {i : Fin L} {z : Label L}

def detect (z : Label L) (s : Finset (Fin L)) (x : Row L) (j : Fin L) :=
  if j ∈ s then rightN (bad z j) (hold z x j) else 0
def windowP (z : Label L) (s : Finset (Fin L)) :=
  energy (fun x => ∑ j, detect z s x j)
def remP (z : Label L) (s : Finset (Fin L)) (i : Fin L) (hl : l < L) :=
  energy (fun y : Rest i l => ∑ j ∈ (segmentSites i l)ᶜ,
    detect z s (glue i hl (emptyRow l,y)) j)
def scan (μ β : ℝ) (f : ℝ → ℝ) (z : Label L) (s : Finset (Fin L)) :=
  (table (heldH μ z) (windowP z s)).opt β f

lemma scan_full (μ β : ℝ) (f : ℝ → ℝ) (z : Label L) :
    scan μ β f z Finset.univ = (held μ z).opt β f := by
  simp [scan,held,windowP,heldP,scalarP,detect]

lemma scalar_dark {ι : Type} [Fintype ι] [DecidableEq ι] {H : Op ι} (h : H.IsHermitian)
    (c β : ℝ) (f : ℝ → ℝ) :
    (table H (energy fun _ => c)).opt β f = 0 := by
  have he : (table H (energy fun _ => c)).current = 0 := by
    unfold table
    rw [(frame_modes h).current,energy,← Matrix.smul_one_eq_diagonal]
    simp [comm]
  rw [Table.opt,he,response_zero]

lemma scan_end (μ β : ℝ) (f : ℝ → ℝ) (z : Label L) (s : Finset (Fin L))
    (hs : ∀ j ∈ s, bad z j = true) : scan μ β f z s = 0 := by
  have he : windowP z s = energy (fun _ => ∑ j, detect z s (emptyRow L) j) := by
    apply congrArg energy
    funext x
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ s
    · simp [detect,h,hold,hs j h]
    · simp [detect,h]
  rw [scan,he,scalar_dark (held_herm _ _)]

lemma Run.read (h : Run z i l) (μ β : ℝ) (f : ℝ → ℝ) (t s : Finset (Fin L))
    (E : Row l → ℝ)
    (he : ∀ u : Row l × Rest i l, ∑ k : Fin l, detect z t (glue i h.short u) (inner i l k) = E u.1)
    (ht : ∀ j, j ∉ segmentSites i l → (j ∈ t ↔ j ∈ s)) :
    scan μ β f z t =
      (table (segH μ (wallLeft z i) (wallRight z i l) l) (energy E)).opt β f +
        (table (remH μ z i h.short) (remP z s i h.short)).opt β f := by
  have hp : (windowP z t).submatrix (glue i h.short) (glue i h.short) =
      plusJ (energy E) (remP z s i h.short) := by
    rw [windowP,remP,plus_energy]
    have hh {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (F : ι → ℝ) (e : κ ≃ ι) :
        (energy F).submatrix e e = energy (F ∘ e) := Matrix.submatrix_diagonal_equiv _ _
    rw [hh]
    apply congrArg energy
    funext u
    simp only [Function.comp_apply,plusE]
    rw [← Finset.sum_add_sum_compl (segmentSites i l),arc_sum i h.short,he]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hv := Finset.mem_compl.mp hj
    simp only [detect,hold,ht j hv,glue_out i h.short _ j hv]
  rw [scan,← (table_move (held_herm μ z) (windowP z t) (glue i h.short) β f).2,
    h.held_eq,hp,(table_sum (seg_herm _ _ _ _) (remHerm _ _ _ _) _ _ _ _).2,Table.sum_opt]

def sectionOpt (μ β : ℝ) (f : ℝ → ℝ) (z : Label L) (i : Fin L) (l : ℕ) :=
  (fragment μ (wallLeft z i) (wallRight z i l) l).opt β f

lemma Run.remove (h : Run z i l) (μ β : ℝ) (f : ℝ → ℝ) (s : Finset (Fin L))
    (hs : segmentSites i l ⊆ s) :
    scan μ β f z s = sectionOpt μ β f z i l + scan μ β f z (s \ segmentSites i l) := by
  have h0 := h.read μ β f (s \ segmentSites i l) s (fun _ => 0) (by
    intro u
    exact Finset.sum_eq_zero fun k _ => by simp [detect,inner_mem i l k])
    (fun j hj => by simp [hj])
  rw [scalar_dark (seg_herm _ _ _ _),zero_add] at h0
  rw [h0]
  refine h.read μ β f s s (scalarP (fun _ => false) 1) ?_ (fun _ _ => Iff.rfl)
  intro u
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := inner_mem i l k
  simp [detect,hs hk,hold,h.clear_arc _ hk,glue_in]

end Thermal
