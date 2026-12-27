module

public import Thermal.Bias

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def pairMass (i j : ℕ) := |((i:ℝ)-j)/(i+j)|
def partWeight (s : Parts) :=
  ∏ i ∈ s, massOne i * ∏ j ∈ s.erase i, pairMass i j

variable {s : Parts} {i j : ℕ}

lemma pairMass_symm (i j : ℕ) : pairMass i j = pairMass j i := by
  rw [pairMass,pairMass,← neg_sub,neg_div,abs_neg,add_comm]
lemma pairMass_pos (h : i ≠ j) : 0 < pairMass i j := by
  have ht : 0 < (i:ℝ)+j := by exact_mod_cast (by omega : 0 < i+j)
  exact abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) ht.ne')

lemma partWeight_pos (s : Parts) : 0 < partWeight s :=
  Finset.prod_pos fun i _ => mul_pos (massOne_pos i) (Finset.prod_pos fun _ hj =>
    pairMass_pos (Finset.mem_erase.mp hj).1.symm)

lemma log_partWeight (s : Parts) : Real.log (partWeight s) =
    ∑ i ∈ s, (Real.log (massOne i) + ∑ j ∈ s.erase i, logRatio i j) := by
  have he (i : ℕ) (j : ℕ) (hj : j ∈ s.erase i) := pairMass_pos (Finset.mem_erase.mp hj).1.symm
  have hh (i : ℕ) := Finset.prod_pos (s:=s.erase i) (he i)
  rw [partWeight, Real.log_prod (fun i _ => (mul_pos (massOne_pos i) (hh i)).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_mul (massOne_pos i).ne' (hh i).ne',Real.log_prod (fun j hj => (he i j hj).ne')]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have ht := (Finset.mem_erase.mp hj).1.symm
  have hu : 0 < (i:ℝ)+j := by exact_mod_cast (by omega : 0 < i+j)
  rw [pairMass,Real.log_abs,Real.log_div (sub_ne_zero.mpr (by exact_mod_cast ht)) hu.ne',logRatio]

lemma part_insert (hi : i ∉ s) :
    partWeight (insert i s) = partWeight s * massOne i * ∏ j ∈ s, pairMass i j ^ 2 := by
  unfold partWeight
  rw [Finset.prod_insert hi,Finset.erase_insert hi]
  have he (j : ℕ) (hj : j ∈ s) :
      massOne j * (∏ k ∈ (insert i s : Parts).erase j, pairMass j k) =
      (massOne j * ∏ k ∈ s.erase j, pairMass j k) * pairMass i j := by
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    rw [Finset.erase_insert_of_ne hne,Finset.prod_insert (fun h => hi (Finset.mem_erase.mp h).2),
      pairMass_symm j i]
    ring
  rw [Finset.prod_congr rfl he,Finset.prod_mul_distrib,Finset.prod_pow]
  ring

end Thermal
