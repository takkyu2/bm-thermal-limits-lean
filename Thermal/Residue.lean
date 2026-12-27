module

public import Thermal.FactorBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

abbrev Parts := Finset ℕ
def partSize (s : Parts) := ∑ i ∈ s, i
def ProperParts (s : Parts) := 0 ∉ s

def residueFactor (p : ℕ → ℝ) (a z : ℝ) (i : ℕ) := 1 + a * i / (z-p i)
def residue (p : ℕ → ℝ) (a : ℝ) (s : Parts) (i : ℕ) :=
  i * ∏ j ∈ s.erase i, residueFactor p a (p i) j

variable {p : ℕ → ℝ} {s : Parts} {i j : ℕ}
lemma residue_head (p : ℕ → ℝ) (a : ℝ) (hi : i ∉ s) :
    residue p a (insert i s) i = i * ∏ j ∈ s, residueFactor p a (p i) j := by
  rw [residue,Finset.erase_insert hi]

lemma residue_tail (p : ℕ → ℝ) (a : ℝ) (hi : i ∉ s) (hj : j ∈ s) :
    residue p a (insert i s) j =
      residue p a s j * residueFactor p a (p j) i := by
  have he : i ≠ j := fun h => hi (h.symm ▸ hj)
  rw [residue,residue,Finset.erase_insert_of_ne he,
    Finset.prod_insert (fun h => hi (Finset.mem_erase.mp h).2)]
  ring

lemma residue_term {u v z : ℝ} (w d : ℝ) (hu : z ≠ u) (hv : z ≠ v) (he : v ≠ u) :
    (1+w/(z-u)) * (d/(z-v)) =
      (d/(u-v)) * (w/(z-u)) + (d * (1+w/(v-u))) / (z-v) := by
  have h1 := sub_ne_zero.mpr hu
  have h2 := sub_ne_zero.mpr hv
  have h3 := sub_ne_zero.mpr he
  rw [show u-v = -(v-u) by ring]
  field_simp
  ring

lemma residue_identity (a : ℝ) (hp : InjOn p s) :
    (∑ i ∈ s, residue p a s i) = partSize s ∧
    ∀ z : ℝ, (∀ i ∈ s, z ≠ p i) →
      (∏ i ∈ s, residueFactor p a z i) = 1 + ∑ i ∈ s, a * residue p a s i / (z-p i) := by
  induction s using Finset.induction_on with
  | empty => simp [partSize]
  | @insert i s hi ih =>
    have ho := hp.mono (show (s:Set ℕ) ⊆ (↑(insert i s : Parts):Set ℕ)
      from fun _ h => Finset.mem_insert_of_mem h)
    obtain ⟨hm,hv⟩ := ih ho
    have he (j : ℕ) (hj : j ∈ s) : p i ≠ p j :=
      fun h => hi ((hp (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) h).symm ▸ hj)
    have ht := (residue_head p a hi).trans (congrArg ((i:ℝ)*·) (hv _ he))
    constructor
    · rw [Finset.sum_insert hi,ht,partSize,Finset.sum_insert hi,Nat.cast_add,
        show (↑(∑ j ∈ s, j) : ℝ) = _ from hm.symm]
      rw [mul_add,mul_one,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [residue_tail _ _ hi hj,residueFactor,show p j - p i = -(p i-p j) by ring,div_neg]
      ring
    intro z hz
    have h0 := hz i (Finset.mem_insert_self _ _)
    have hz' (j : ℕ) (hj : j ∈ s) := hz j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,hv z hz',Finset.sum_insert hi,ht,
      mul_add,mul_one,residueFactor,← mul_assoc a,
      mul_add (a * i),mul_one,add_div,add_assoc,add_assoc (a * i / (z - p i))]
    simp only [Finset.mul_sum,Finset.sum_div]
    congr 1
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [residue_tail _ _ hi hj,residueFactor]
    convert residue_term (a*i) (a*residue p a s j) h0 (hz' j hj) (he j hj).symm using 1
    ring

end Thermal
