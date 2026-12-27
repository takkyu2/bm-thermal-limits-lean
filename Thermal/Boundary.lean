module

public import Thermal.Fragment

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {L l : ℕ} [NeZero L] {i : Fin L} {z : Label L}

def remDrive {i : Fin L} {l : ℕ} (j : {j // j ∉ segmentSites i l}) : Op (Rest i l) :=
  ∑ c, permOp (remToggle j c)
def remQuantum (z : Label L) (i : Fin L) (l : ℕ) : Op (Rest i l) :=
  ∑ j : {j // j ∉ segmentSites i l}, if bad z j.val then 0 else remDrive j
def remH (μ : ℝ) (z : Label L) (i : Fin L) (hl : l < L) :=
  energy (remV μ z i hl) - remQuantum z i l

lemma remHerm (μ : ℝ) (z : Label L) (i : Fin L) (hl : l < L) :
    (remH μ z i hl).IsHermitian := by
  refine (herm_energy _).sub (herm_sum _ fun j _ => ?_)
  split
  · simp [Matrix.IsHermitian]
  refine herm_sum _ fun c _ => perm_herm ?_
  intro y
  funext k
  by_cases h : k = j <;> simp [remToggle,h,change_twice]

lemma drive_in (i : Fin L) (hl : l < L) (u v : Row l × Rest i l) (k : Fin l) :
    drive (inner i l k) (glue i hl u) (glue i hl v) =
      if u.2 = v.2 then drive k u.1 v.1 else 0 := by
  simp only [drive,Matrix.sum_apply,apply_sum_cut]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : glue i hl u = toggle (inner i l k) c (glue i hl v) ↔
      u.2 = v.2 ∧ u.1 = toggle k c v.1 := by
    rw [← (cut_inj i l).eq_iff,cut_inside i hl,glue_cut,glue_cut,Prod.ext_iff]
    exact and_comm
  simp only [permOp,Matrix.of_apply,he,ite_and]

lemma drive_out (i : Fin L) (hl : l < L) (u v : Row l × Rest i l)
    (j : {j // j ∉ segmentSites i l}) :
    drive j.val (glue i hl u) (glue i hl v) =
      if u.1 = v.1 then remDrive j u.2 v.2 else 0 := by
  simp only [drive,remDrive,Matrix.sum_apply,apply_sum_cut]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : glue i hl u = toggle j.val c (glue i hl v) ↔
      u.1 = v.1 ∧ u.2 = remToggle j c v.2 := by
    rw [← (cut_inj i l).eq_iff,cut_outside,glue_cut,glue_cut,Prod.ext_iff]
  simp only [permOp,Matrix.of_apply,he,ite_and]

lemma Run.quantum_eq (h : Run z i l) :
    (quantum (bad z)).submatrix (glue i h.short) (glue i h.short) =
      plusJ (quantum (L := l) (fun _ => false)) (remQuantum z i l) := by
  ext u v
  simp only [quantum,remQuantum,plusJ,Matrix.of_apply,Matrix.submatrix_apply,
    Matrix.sum_apply,Bool.false_eq_true,ite_false,apply_sum_cut]
  rw [← Finset.sum_add_sum_compl (segmentSites i l),arc_sum i h.short,rest_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [h.clear_arc _ (inner_mem _ _ _),ite_eq_right (by decide),drive_in]
  · refine Finset.sum_congr rfl fun j _ => ?_
    cases h0 : bad z j.val <;> simp [drive_out i h.short u v j]

lemma plus_sub {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (A B : Op ι) (C D : Op κ) :
    plusJ A C - plusJ B D = plusJ (A-B) (C-D) := by
  ext x y
  by_cases h : x.1 = y.1 <;> by_cases g : x.2 = y.2 <;>
    simp [plusJ,h,g]
  ring

lemma sub_energy_move {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι)
    (f : ι → ℝ) (A : Op ι) :
    (energy f - A).submatrix e e = energy (f ∘ e) - A.submatrix e e := by
  change (energy f).submatrix e e - _ = _
  rw [energy,Matrix.submatrix_diagonal_equiv]
  rfl

lemma Run.held_eq (h : Run z i l) (μ : ℝ) :
    (heldH μ z).submatrix (glue i h.short) (glue i h.short) =
      plusJ (segH μ (wallLeft z i) (wallRight z i l) l) (remH μ z i h.short) := by
  rw [heldH,sub_energy_move,h.quantum_eq,segH,remH,← plus_sub,plus_energy]
  exact congrArg (fun g => energy g - _) (funext (h.val_eq μ))

end Thermal
