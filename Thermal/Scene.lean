module

public import Thermal.Contract

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

open scoped Fin.CommRing

variable {L : ℕ} [NeZero L]
def shift (i : Fin L) (p : ℤ) := i + (p : Fin L)

@[simp] lemma shift_zero (i : Fin L) : shift i 0 = i := by simp [shift]
@[simp] lemma shift_add (i : Fin L) (p q : ℤ) :
    shift i (p+q) = shift i p + (q:Fin L) := by simp [shift,add_assoc]
lemma sum_shift {α : Type} [AddCommMonoid α] (f : Fin L → α) (p : ℤ) :
    ∑ i, f (shift i p) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight (p:Fin L)) f

def radius (r : ℕ) := Finset.Icc (-(r:ℤ)) r
lemma mem_radius {p : ℤ} {r : ℕ} : p ∈ radius r ↔ p.natAbs ≤ r := by
  rw [radius,Finset.mem_Icc]; omega

def halfM (i : Fin L) (b : Bool) : Major L := if b then oddM i else evenM i

def chargeAt (a : Cuts L) (ρ : Ensemble (Row L)) (i : Fin L) :=
  ((if i = 0 then (1:ℝ) else 0) + if a i then 1 else 0) +
    ∑ c : Color, ∑ b : Bool, ρ.obs (numOp ((strand L c).front (halfM i b)))

lemma chargeAt_nn (a : Cuts L) (ρ : Ensemble (Row L)) (i : Fin L) :
    0 ≤ chargeAt a ρ i := by
  apply add_nonneg
  · split_ifs <;> norm_num
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ρ.positive _

lemma chargeAt_sum (a : Cuts L) (ρ : Ensemble (Row L)) :
    ∑ i, chargeAt a ρ i = 1 + defects a + ∑ c : Color, 2 * countQ (strand L c) ρ := by
  simp only [chargeAt,Finset.sum_add_distrib,Fintype.sum_ite_eq',defects]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Wire.front_count,major_sum]
  simp [halfM,add_comm]

structure Scene where
  len : ℕ
  nz : NeZero len
  origin : Fin len
  a : Cuts len
  state : Ensemble (Row len)
  twistEnd : Bool
attribute [instance] Scene.nz

namespace Scene
def loc (s : Scene) (p : ℤ) := shift s.origin p
def load (s : Scene) (r : ℕ) := ∑ p ∈ radius r, chargeAt s.a s.state (s.loc p)

lemma load_nn (s : Scene) (r : ℕ) : 0 ≤ s.load r :=
  Finset.sum_nonneg fun _ _ => chargeAt_nn _ _ _
lemma load_mono (s : Scene) : Monotone s.load := by
  intro r t h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ h' => mem_radius.mpr ((mem_radius.mp h').trans h)
  · exact fun _ _ _ => chargeAt_nn _ _ _

def cold : Filter Scene where
  sets := {U | ∃ r : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ s : Scene, s.load r < δ → s ∈ U}
  univ_sets := ⟨0,1,one_pos,fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨r,δ,h,k⟩ h'
    exact ⟨r,δ,h,fun s g => h' (k s g)⟩
  inter_sets := by
    rintro _ _ ⟨r,d,h,k⟩ ⟨t,e,h',k'⟩
    refine ⟨max r t,min d e,lt_min h h',fun s g =>
      ⟨k s ((s.load_mono (le_max_left _ _)).trans_lt (lt_min_iff.mp g).1),
       k' s ((s.load_mono (le_max_right _ _)).trans_lt (lt_min_iff.mp g).2)⟩⟩

lemma small (r : ℕ) {δ : ℝ} (hd : 0 < δ) : ∀ᶠ s in cold, s.load r < δ :=
  ⟨r,δ,hd,fun _ h => h⟩

lemma spot (p : ℤ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s in cold, chargeAt s.a s.state (s.loc p) < δ := by
  filter_upwards [small p.natAbs hd] with s hs
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => chargeAt s.a s.state (s.loc j))
    (fun _ _ => chargeAt_nn _ _ _) (mem_radius.mpr le_rfl)) hs

lemma clean (p : ℤ) : ∀ᶠ s in cold, s.loc p ≠ 0 ∧ s.a (s.loc p) = false := by
  filter_upwards [spot p one_pos] with s hs
  have he := (le_add_of_nonneg_right (show 0 ≤ ∑ c, ∑ b,
      s.state.obs (numOp ((strand s.len c).front (halfM (s.loc p) b))) from
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => s.state.positive _)).trans_lt hs
  by_cases h : s.loc p = 0 <;> cases g : s.a (s.loc p) <;> simp [h,g] at he ⊢
  all_goals split at he <;> norm_num at he

lemma interior (r : ℕ) : ∀ᶠ s in cold, r < s.origin.val ∧ s.origin.val + r < s.len := by
  filter_upwards [(eventually_all_finset (radius r)).mpr (fun p _ => clean p)] with s hs
  have hi : ((s.origin.val:ℕ) : Fin s.len) = s.origin := by
    apply Fin.ext; rw [Fin.val_natCast,Nat.mod_eq_of_lt s.origin.isLt]
  constructor
  · by_contra! h
    apply (hs (-(s.origin.val:ℤ)) (mem_radius.mpr (by omega))).1
    simp [loc,shift,hi]
  · by_contra! h
    apply (hs ((s.len:ℤ)-s.origin.val) (mem_radius.mpr (by omega))).1
    simp [loc,shift,hi]

lemma long : Tendsto Scene.len cold atTop := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [interior r] with s hs
  omega

lemma coord (p : ℤ) :
    ∀ᶠ s in cold, ((s.loc p).val:ℤ) = s.origin.val + p := by
  filter_upwards [interior p.natAbs] with s hs
  have hi : ((s.origin.val:ℕ) : Fin s.len) = s.origin := by
    apply Fin.ext; rw [Fin.val_natCast,Nat.mod_eq_of_lt s.origin.isLt]
  have he : s.loc p = ((s.origin.val + p:ℤ):Fin s.len) := by
    simp [loc,shift,hi]
  rw [he,Fin.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end Scene

end Thermal
