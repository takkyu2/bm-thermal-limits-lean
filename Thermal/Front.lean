module

public import Thermal.Low

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

def frontCoeff (m : Major L) (j : Fin L) : ℂ := 2 * amp L * conj (ω L (ns j) ^ m.val)
def contraction (L : ℕ) (d : ℝ) : ℂ := ((L:ℂ)⁻¹ * ∑ j : Fin L, ω L (ns j * d))

lemma scaled_amp (L : ℕ) : 2 * amp L * (2 * amp L) = (L:ℂ)⁻¹ := by
  rw [show (2:ℂ) * amp L * (2 * amp L) = 2 * (amp L * amp L * 2) by ring,amp_sq]
  rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul]

namespace Wire
variable (w : Wire ι L)
def front (m : Major L) : Op ι := ∑ j, frontCoeff m j • w.ann j

lemma decompose (m : Major L) : w.χ m = w.front m + (w.front m)ᴴ := by
  have h := w.inversion (1/2) m
  rw [ns_halves (fun x => conj (ω L x ^ m.val) • w.mode x) (fun x y h => by rw [h,w.mode_congr h])] at h
  rw [← h,front,Matrix.conjTranspose_sum,← Finset.sum_add_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_add,frontCoeff,ann,Matrix.conjTranspose_smul,Complex.star_def,map_mul,
    map_ofNat,conj_amp,starRingEnd_self_apply,w.mode_adj,ωneg,← map_pow,smul_smul]

omit [NeZero L] in
lemma front_anti (m n : Major L) :
    anti (w.front m) (w.χ n) =
      contraction L (n.val - (m.val:ℝ)) • (1:Op ι) := by
  rw [front,anti_sum,contraction,Finset.mul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [anti_smul,ann,w.mode_chi,smul_smul,frontCoeff,← scaled_amp]
  congr 1
  rw [mul_sub,ωsub,ωpow,ωpow,mul_comm (ns j) (n.val:ℝ),mul_comm (ns j) (m.val:ℝ)]
  ring

lemma front_coeff_sum (j k : Fin L) :
    ∑ m : Major L, conj (frontCoeff m j) * frontCoeff m k = if j = k then 2 else 0 := by
  calc
    _ = (L:ℂ)⁻¹ * ∑ m : Major L, ω L (ns j - ns k) ^ m.val := by
      rw [Finset.mul_sum,← scaled_amp]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [frontCoeff,map_mul,map_ofNat,conj_amp,starRingEnd_self_apply,
        ωsub,mul_pow,map_pow]
      ring
    _ = _ := by
      by_cases h : j = k
      · subst k
        have he : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
        simp [Major,he,mul_left_comm (L:ℂ)⁻¹]
      · have ha : ω L (ns j - ns k) ≠ 1 := by
          apply ωne_one (sub_ne_zero.mpr (by simpa [ns,Fin.ext_iff] using h))
          exact abs_lt.mpr (by constructor <;> linarith [ns_lo j,ns_lo k,ns_hi j,ns_hi k])
        have hb : ω L (ns j - ns k) ^ (2*L) = 1 := by
          rw [ωsub,mul_pow,← map_pow,ωns,ωns]; simp
        rw [major_geom _ hb ha,mul_zero,ite_eq_right h]

lemma parseval :
    ∑ m, numOp (w.front m) = (2:ℂ) • ∑ j, numOp (w.ann j) := by
  simp only [front,numOp,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm (frontCoeff _ _) (conj _),← Finset.sum_smul,front_coeff_sum,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma front_count (ρ : Ensemble ι) :
    ∑ m, ρ.obs (numOp (w.front m)) = 2 * countQ w ρ := by
  rw [← map_sum,w.parseval,← Complex.ofReal_ofNat,ρ.real_mul,map_sum,countQ]
end Wire

end Thermal
