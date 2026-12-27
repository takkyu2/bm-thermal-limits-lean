module

public import Thermal.Gate

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

open scoped Fin.CommRing
variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι]

def around (i : Fin L) (r : ℕ) := (radius r).image (shift i)

lemma around_le (i : Fin L) (r : ℕ) : (around i r).card ≤ 2*r+1 := by
  apply Finset.card_image_le.trans
  rw [radius,Int.card_Icc]
  omega
lemma around_mono {i j : Fin L} {r k : ℕ} (hj : j ∈ around i r) (h : r ≤ k) :
    j ∈ around i k := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image.mpr ⟨p,mem_radius.mpr ((mem_radius.mp hp).trans h),rfl⟩
lemma around_next {i j : Fin L} {r : ℕ} (hj : j ∈ around i r) :
    j+1 ∈ around i (r+1) := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
  rw [mem_radius] at hp
  exact Finset.mem_image.mpr ⟨p+1,mem_radius.mpr (by omega),by simp⟩
lemma around_prev {i j : Fin L} {r : ℕ} (hj : j+1 ∈ around i r) :
    j ∈ around i (r+1) := by
  obtain ⟨p,hp,h⟩ := Finset.mem_image.mp hj
  rw [mem_radius] at hp
  exact Finset.mem_image.mpr ⟨p+(-1),mem_radius.mpr (by omega),by simp [h]⟩
lemma around_self (i : Fin L) (r : ℕ) : i ∈ around i r :=
  Finset.mem_image.mpr ⟨0,mem_radius.mpr (by simp),shift_zero _⟩

lemma cm_sum {κ : Type} (T : Finset κ) (A : κ → Op ι) (B : Op ι) :
    comm (∑ i ∈ T, A i) B = ∑ i ∈ T, comm (A i) B := by
  simp only [comm,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
lemma cm_zero {A B : Op ι} (h : Commute A B) : comm A B = 0 := sub_eq_zero.mpr h.eq
lemma cm_far {A B C : Op ι} (h : Commute A B) (k : Commute A C) :
    Commute A (comm B C) := (h.mul_right k).sub_right (k.mul_right h)
lemma cm_bound [DecidableEq ι] (A B : Op ι) : ‖comm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le A B,norm_mul_le B A]

lemma diag_pair_comm [DecidableEq ι] (u v : ι → ℝ) : Commute (energy u) (energy v) := by
  show energy u * energy v = _
  simp [energy,Matrix.diagonal_mul_diagonal,mul_comm]
omit [NeZero L] in
lemma drive_diag (i : Fin L) (f : Row L → ℝ)
    (h : ∀ c x, f (toggle i c x) = f x) : Commute (drive i) (energy f) := by
  refine Commute.sum_left _ _ _ fun c _ => ?_
  show permOp (toggle i c) * energy f = _
  ext x y
  rw [energy,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases e : x = toggle i c y
  · rw [e,h,mul_comm]
  · simp [permOp,e]

omit [NeZero L] in
lemma drive_drive {i j : Fin L} (h : i ≠ j) : Commute (drive i) (drive j) := by
  refine Commute.sum_left _ _ _ fun c _ => Commute.sum_right _ _ _ fun d _ => ?_
  show permOp (toggle i c) * permOp (toggle j d) = _
  rw [perm_mul,perm_mul]
  apply congrArg permOp
  funext x k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp [Function.comp,toggle,hi,hj,h,Ne.symm h]

variable {μ : ℝ} {a : Cuts L} {t : Bool} {i j : Fin L}
lemma gate_spin (h : i ≠ j) : Commute (gate μ a t i) (spinO a j) := by
  refine Commute.sub_left (diag_pair_comm _ _) ?_
  split
  · apply Commute.zero_left
  · exact drive_diag _ _ (fun _ _ => by simp [toggle,h.symm])

lemma gate_comm (h : i ≠ j) (h' : i ≠ j+1) (k : i+1 ≠ j) :
    Commute (gate μ a t i) (gate μ a t j) := by
  refine Commute.sub_left (Commute.sub_right (diag_pair_comm _ _) ?_)
    (Commute.sub_right ?_ ?_)
  · split
    · apply Commute.zero_right
    exact (drive_diag j _ fun _ _ => by simp [hDiag,toggle,h,k]).symm
  · split
    · apply Commute.zero_left
    exact drive_diag i _ fun _ _ => by simp [hDiag,toggle,h.symm,h'.symm]
  · split_ifs <;> first | apply Commute.zero_left | apply Commute.zero_right | exact drive_drive h

structure Reach (μ : ℝ) (a : Cuts L) (t : Bool) (i : Fin L) (r : ℕ)
    (A : Op (Row L)) : Prop where
  outer : ∀ j, j ∉ around i r → Commute (spinO a j) A
  inner : ∀ j, j ∉ around i r → j+1 ∉ around i r → Commute (gate μ a t j) A

lemma spin_reach (μ : ℝ) (a : Cuts L) (t : Bool) (i : Fin L) :
    Reach μ a t i 0 (spinO a i) where
  outer _ _ := diag_pair_comm _ _
  inner j h _ := gate_spin (by rintro rfl; exact h (around_self _ _))

namespace Reach
variable {A : Op (Row L)} {r : ℕ} (h : Reach μ a t i r A)
include h

lemma expand : comm (rowHam μ a t) A =
    ∑ j ∈ around i (r+1), comm (gate μ a t j) A := by
  rw [rowHam,cm_sum]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj =>
    cm_zero (h.inner j (fun k => hj (around_mono k (by omega)))
      (fun k => hj (around_prev k))))).symm

lemma advance : Reach μ a t i (r+2) (comm (rowHam μ a t) A) := by
  rw [h.expand]
  constructor
  · intro j hj
    refine Commute.sum_right _ _ _ fun u hu => cm_far ?_
      (h.outer _ fun e => hj (around_mono e (by omega)))
    apply Commute.symm
    apply gate_spin
    rintro rfl
    exact hj (around_mono hu (by omega))
  · intro j hj hj'
    refine Commute.sum_right _ _ _ fun u hu => cm_far ?_
      (h.inner _ (fun e => hj (around_mono e (by omega))) (fun e => hj' (around_mono e (by omega))))
    exact gate_comm (fun e => hj (e.symm ▸ around_mono hu (by omega)))
      (fun e => hj (e.symm ▸ around_next hu)) (fun e => hj' (e.symm ▸ around_mono hu (by omega)))

lemma contract : comm (wholeO a) A = ∑ j ∈ around i r, comm (spinO a j) A := by
  rw [wholeO,cm_sum]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ e => cm_zero (h.outer j e))).symm

end Reach

end Thermal
