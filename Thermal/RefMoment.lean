module

public import Thermal.ManyEnergy

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]
def totalRate (S : QuadSet L) :=
  (((branchSum S)ᴴ * branchSum S).trace).re

lemma ret_on (S T : QuadSet L) :
    bigProj S * branchSum T = if S = T then branchSum T else 0 := by
  rw [← branch_eq,← Matrix.mul_assoc,← Matrix.mul_assoc]
  by_cases he : S = T
  · subst T; rw [(big_line _).sq,ite_eq_left rfl]
  obtain ⟨c,hc⟩ := not_forall.mp (mt funext he)
  have hz : bigProj S * bigProj T = 0 := by
    rw [bigProj,bigProj,bundle_mul]
    ext x y
    rw [bundle_apply,Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ c)
      (by rw [ramProj,ramProj,(chain L).rAnn_car.orthogonal hc]; rfl)
  rw [hz,Matrix.zero_mul,Matrix.zero_mul,ite_eq_right he]

lemma nested_act (μ : ℝ) (n : ℕ) :
    nest (rowRef μ L) n (wholeO (clearRow L)) * ground L =
    ∑ S, ((omegaR S:ℂ)^n) • branchSum S := by
  induction n with
  | zero => simp [nest,branch_all]
  | succ n ih =>
    rw [nest_succ,comm,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc (nest _ _ _),
      ground_eigen,Matrix.mul_smul,ih,Finset.mul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Matrix.mul_smul,excited_eigen,smul_smul,smul_smul,← sub_smul]
    congr 1
    push_cast
    ring

lemma even_rate (μ : ℝ) (k : ℕ) :
    refMom μ (2*k+1) L (nsBit L) =
      2 / (L:ℝ) * ∑ S : QuadSet L, omegaR S^(2*k+1) * totalRate S := by
  let n := 2*k+1
  let H := rowRef μ L
  let A := wholeO (clearRow L)
  have ha : Aᴴ = A := by simp only [A,wholeO,Matrix.conjTranspose_sum,spin_herm]
  have he := (nest_adjoint (rowHam_star μ (clearRow L) (nsBit L)) ha k).2

  have ho : (refState L).obs (comm A (nest H n A)) =
      2 * (refState L).obs (A * nest H n A) := by
    have hh := odd_obs (refState L) ha he
    change (refState L).obs (comm A (nest H n A)) =
      -2 * (refState L).obs (nest H n A * A) at hh
    rw [comm,map_sub] at hh ⊢
    linarith
  have hp : (refState L).obs (A * nest H n A) =
      ∑ S : QuadSet L, omegaR S^n * totalRate S := by
    rw [Ensemble.obs_eq,Ensemble.ev_eq]
    change ((ground L)ᴴ * (A * nest H n A) * ground L).trace.re = _
    rw [Matrix.mul_assoc,Matrix.mul_assoc A,nested_act,Finset.mul_sum,Finset.mul_sum,
      Matrix.trace_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hr : (ground L)ᴴ * (A * branchSum S) = (branchSum S)ᴴ * branchSum S := by
      rw [← Matrix.mul_assoc]
      calc
        _ = (ground L)ᴴ * A * (bigProj S * branchSum S) := by rw [ret_on,ite_eq_left rfl]
        _ = _ := by
          conv_rhs => lhs; rw [← branch_eq]
          rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(big_line S).herm,
            ha,← Matrix.mul_assoc,← Matrix.mul_assoc]
    rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,hr,← Complex.ofReal_pow,
      Complex.re_ofReal_mul,totalRate]
  change (refState L).obs (comm A (nest H n A)) / L = _
  rw [ho,hp]
  unfold n
  ring

end Thermal
