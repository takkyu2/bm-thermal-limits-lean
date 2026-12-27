module

public import Thermal.Wave

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {L : ℕ}

def anti (A B : Op ι) := A * B + B * A

omit [DecidableEq ι] in
lemma anti_flip (A B : Op ι) : anti A B = anti B A := add_comm _ _
omit [DecidableEq ι] in
lemma anti_adj (A B : Op ι) : anti Aᴴ Bᴴ = (anti A B)ᴴ := by
  simp [anti,add_comm]
omit [DecidableEq ι] in
lemma anti_add (A B C : Op ι) : anti (A+B) C = anti A C + anti B C := by
  simp [anti,add_mul,mul_add]; abel
omit [DecidableEq ι] in
lemma anti_smul (z : ℂ) (A B : Op ι) : anti (z • A) B = z • anti A B := by
  simp [anti,smul_mul_assoc,mul_smul_comm,smul_add]
omit [DecidableEq ι] in
lemma anti_sum [Fintype κ] (A : κ → Op ι) (B : Op ι) :
    anti (∑ i, A i) B = ∑ i, anti (A i) B := by
  simp [anti,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]

structure CAR [DecidableEq κ] (d : κ → Op ι) : Prop where
  aa : ∀ i j, anti (d i) (d j) = 0
  ac : ∀ i j, anti (d i) (d j)ᴴ = if i = j then 1 else 0

def amp (L : ℕ) : ℂ := ((2 * Real.sqrt L : ℝ) : ℂ)⁻¹

@[simp] lemma conj_amp (L : ℕ) : conj (amp L) = amp L := by
  unfold amp
  rw [map_inv₀,Complex.conj_ofReal]

lemma amp_sq (L : ℕ) : amp L * amp L * 2 = (2 * (L:ℂ))⁻¹ := by
  unfold amp
  rw [← mul_inv,← pow_two,← Complex.ofReal_pow,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  ring_nf

namespace Wire
variable (w : Wire ι L)

def linM (v : Major L → ℂ) := ∑ m, v m • w.χ m
def mode (x : ℝ) := amp L • w.linM (fun m => ω L x ^ m.val)

lemma anti_linM (v : Major L → ℂ) (m : Major L) :
    anti (w.linM v) (w.χ m) = (2 * v m) • (1:Op ι) := by
  rw [linM,anti_sum]
  simp only [anti_smul]
  simp only [anti,w.χCAR,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true]
  rw [mul_comm (2:ℂ),mul_smul]
  rw [← one_add_one_eq_two (R := ℂ),add_smul,one_smul,one_add_one_eq_two]

lemma anti_linM_linM (u v : Major L → ℂ) :
    anti (w.linM u) (w.linM v) = (2 * (∑ m, u m * v m)) • (1:Op ι) := by
  rw [linM,anti_sum,Finset.mul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [anti_smul,anti_flip,w.anti_linM,smul_smul]
  ring_nf

lemma mode_adj (x : ℝ) : (w.mode x)ᴴ = w.mode (-x) := by
  simp only [mode,linM,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,Complex.star_def,
    conj_amp,map_pow,w.χherm,ωneg]

lemma mode_chi (x : ℝ) (m : Major L) :
    anti (w.mode x) (w.χ m) = (2 * amp L * ω L x ^ m.val) • (1:Op ι) := by
  rw [mode,anti_smul,w.anti_linM,smul_smul]
  ring_nf

lemma mode_anti (x y : ℝ) :
    anti (w.mode x) (w.mode y) =
      ((2 * (L:ℂ))⁻¹ * (∑ m : Major L, ω L (x+y) ^ m.val)) • (1:Op ι) := by
  rw [mode,mode,anti_smul,anti_flip,anti_smul,anti_flip,w.anti_linM_linM,smul_smul,
    smul_smul,← amp_sq]
  simp only [ωadd,mul_pow,mul_assoc]

variable [NeZero L]
lemma mode_unit (x : ℝ) : anti (w.mode x) (w.mode x)ᴴ = 1 := by
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [w.mode_adj,w.mode_anti]
  simp [Major]
  rw [← mul_inv_rev, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hL), one_smul]

lemma mode_zero {x y : ℝ} (hx : x+y ≠ 0) (hl : |x+y| < 2*(L:ℝ))
    (he : (ω L x)^(2*L) * (ω L y)^(2*L) = 1) : anti (w.mode x) (w.mode y) = 0 := by
  rw [w.mode_anti,major_geom _ (by rw [ωadd,mul_pow,he]) (ωne_one hx hl),mul_zero,zero_smul]

lemma mode_orth {x y : ℝ} {s : ℂ} (hs : s * conj s = 1)
    (hx : x ≠ y) (hl : |x-y| < 2*(L:ℝ)) (ha : ω L x ^ (2*L) = s)
    (hb : ω L y ^ (2*L) = s) : anti (w.mode x) (w.mode y)ᴴ = 0 := by
  rw [w.mode_adj]
  refine w.mode_zero (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hx)
    (by rwa [← sub_eq_add_neg]) ?_
  rw [ωneg,← map_pow,ha,hb,hs]

def ann (j : Fin L) := w.mode (ns j)
lemma ann_car : CAR w.ann := by
  constructor
  · intro i j
    have h := ns_lo i
    have g := ns_lo j
    apply w.mode_zero (ne_of_gt (by linarith))
    · rw [abs_of_pos (by linarith : 0 < ns i + ns j)]
      linarith [ns_hi i,ns_hi j]
    · rw [ωns,ωns]; norm_num
  · intro i j
    split
    · subst j; exact w.mode_unit _
    · rename_i h
      exact w.mode_orth (by simp) (by simpa [ns,Fin.ext_iff] using h)
        (abs_lt.mpr (by constructor <;> linarith [ns_lo i,ns_lo j,ns_hi i,ns_hi j]))
        (ωns i) (ωns j)
end Wire

end Thermal
