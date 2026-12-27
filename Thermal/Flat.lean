module

public import Thermal.Wallis

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def deltaFlat (x : ℝ) := Real.log x - Real.log (x-1/2)
def deltaHalf (x : ℝ) := Real.log (x+1/2) - Real.log (x+1)

lemma log_half (n : ℕ) : Real.log (halfCoeff n) =
    ∑ i : Fin n, deltaHalf i.val := by
  rw [halfCoeff,Real.log_prod (fun _ _ => by positivity),Fin.sum_univ_eq_sum_range (fun i => deltaHalf i)]
  exact Finset.sum_congr rfl fun i _ => Real.log_div (by positivity) (by positivity)

lemma flat_grid (n : ℕ) : flatLog n =
    -(n:ℝ)*Real.log Real.pi + ∑ i : Fin n, ∑ j : Fin n, deltaFlat ((i.val:ℝ) - j.val) := by
  simp [flatLog,deltaFlat,sub_add_eq_sub_sub]

lemma flat_pair (x : ℝ) :
    deltaFlat (x+1) + deltaFlat (-(x+1)) =
      -2*deltaHalf x + Real.log (x+1/2) - Real.log (x+1+1/2) := by
  unfold deltaFlat deltaHalf
  rw [show x+1-1/2=x+1/2 by ring,show -(x+1)-1/2 = -(x+1+1/2) by ring,
    Real.log_neg_eq_log,Real.log_neg_eq_log]
  ring

lemma flat_border (n : ℕ) :
    (∑ i : Fin n, deltaFlat ((i.val:ℝ)-n)) +
      (∑ j : Fin n, deltaFlat ((n:ℝ)-j.val)) + deltaFlat 0 =
      -2*Real.log (halfCoeff n) - Real.log (n+1/2) := by
  have h1 (i : Fin n) : (n:ℝ)-i.rev.val = i.val+1 := by
    have he : i.rev.val+i.val+1=n := by rw [Fin.val_rev]; omega
    have ht : (i.rev.val:ℝ)+i.val+1=n := by exact_mod_cast he
    linarith
  rw [← Finset.sum_add_distrib,← Equiv.sum_comp (Fin.revPerm (n:=n))
    (fun i => deltaFlat ((i.val:ℝ)-n) + deltaFlat ((n:ℝ)-i.val))]
  have he (i : Fin n) :
      deltaFlat ((((Fin.revPerm i).val):ℝ)-n) + deltaFlat ((n:ℝ)-(Fin.revPerm i).val) =
      -2*deltaHalf i.val + (Real.log (i.val+1/2) - Real.log (((i.val+1:ℕ):ℝ)+1/2)) := by
    change deltaFlat ((i.rev.val:ℝ)-n) + deltaFlat ((n:ℝ)-i.rev.val) = _
    rw [← neg_sub, h1,add_comm,flat_pair,Nat.cast_succ]
    ring
  rw [log_half]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.log ((i:ℝ)+1/2) - Real.log (((i+1:ℕ):ℝ)+1/2)),
    Finset.sum_range_sub']
  simp [deltaFlat,Real.log_neg_eq_log]
  ring

lemma flat_step (n : ℕ) : flatLog (n+1) = flatLog n - wallError n := by
  rw [flat_grid,flat_grid,Fin.sum_univ_castSucc,wall_eq]
  simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,sub_self,Finset.sum_add_distrib,
    Nat.cast_succ]
  linarith [flat_border n]

lemma flat_limit : ∃ A : ℝ, 0 < A ∧ Tendsto flatAmplitude atTop (𝓝 A) := by
  obtain ⟨a,ha⟩ := amplitude_converges flatLog flat_step
  exact ⟨Real.exp a,Real.exp_pos _,ha.rexp⟩

end Thermal
