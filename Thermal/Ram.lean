module

public import Thermal.Mode

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ}

def ico : ℂ := ((Real.sqrt 2:ℝ):ℂ)⁻¹
@[simp] lemma conj_ico : conj ico = ico := by rw [ico,map_inv₀,Complex.conj_ofReal]
lemma ico_sq : ico * ico * 2 = 1 := by
  rw [ico,← mul_inv,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num


omit [DecidableEq ι] in
lemma anti_addR (A B C : Op ι) : anti A (B+C) = anti A B + anti A C := by
  rw [anti_flip,anti_add,anti_flip B,anti_flip C]
omit [DecidableEq ι] in
lemma anti_smulR (z : ℂ) (A B : Op ι) : anti A (z • B) = z • anti A B := by
  rw [anti_flip,anti_smul,anti_flip]
namespace Wire
variable [NeZero L] (w : Wire ι L)
def rZero := ico • (w.mode 0 + Complex.I • w.mode L)
def rAnn (j : Fin L) := if j = 0 then w.rZero else w.mode (ram j)

omit [NeZero L] in
lemma mode_0 : (w.mode 0)ᴴ = w.mode 0 := by simp [w.mode_adj]
lemma mode_L : (w.mode L)ᴴ = w.mode L := by
  rw [w.mode_adj]
  simp [mode,ωneg,ωend]
lemma mode_0L : anti (w.mode 0) (w.mode L) = 0 := by
  have hL := Lpos L
  refine w.mode_zero (by linarith) (by rw [zero_add,abs_of_pos hL]; linarith) ?_
  rw [ωzero,ωend,one_pow,one_mul,Even.neg_one_pow (even_two_mul L)]

lemma anti_rZero : anti w.rZero w.rZero = 0 := by
  have h₀ := w.mode_unit 0
  have h₁ := w.mode_unit L
  rw [w.mode_0] at h₀
  rw [w.mode_L] at h₁
  rw [rZero,anti_smul,anti_smulR]
  simp only [anti_add,anti_smul,anti_addR,anti_smulR,w.mode_0L,
    show anti (w.mode L) (w.mode 0) = 0 from (anti_flip _ _).trans w.mode_0L,
    h₀,h₁,smul_zero,zero_add,add_zero]
  simp [smul_smul,Complex.I_mul_I]

lemma rZero_unit : anti w.rZero w.rZeroᴴ = 1 := by
  have h₀ := w.mode_unit 0
  have h₁ := w.mode_unit L
  rw [w.mode_0] at h₀
  rw [w.mode_L] at h₁
  rw [rZero,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Complex.star_def,conj_ico,Complex.conj_I,w.mode_L,w.mode_0]
  rw [anti_smul, anti_smulR]
  simp only [anti_add,anti_smul,anti_addR,anti_smulR,w.mode_0L,
    show anti (w.mode L) (w.mode 0) = 0 from (anti_flip _ _).trans w.mode_0L,
    h₀,h₁,smul_zero,zero_add,add_zero]
  rw [smul_smul (-Complex.I), neg_mul,Complex.I_mul_I, neg_neg,one_smul,← two_smul ℂ,
    smul_smul,smul_smul,ico_sq,one_smul]

lemma rZero_off {x : ℝ} (hx : |x| < L) (hn : x ≠ 0) (h : ω L x ^ (2*L) = 1) :
    anti w.rZero (w.mode x) = 0 := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  have hL := Lpos L
  have he : anti (w.mode 0) (w.mode x) = 0 := w.mode_zero (by simpa)
    (abs_lt.mpr ⟨by linarith,by linarith⟩) (by simp [h])
  have hf : anti (w.mode L) (w.mode x) = 0 := w.mode_zero (by linarith)
    (abs_lt.mpr ⟨by linarith,by linarith⟩) (by rw [ωend,Even.neg_one_pow (even_two_mul L),h,mul_one])
  simp [rZero,anti_smul,anti_add,he,hf]

lemma off_rZero {j : Fin L} (hj : j ≠ 0) : anti w.rZero (w.mode (ram j)) = 0 :=
  w.rZero_off (by rw [abs_of_nonneg (ram_nn _)]; exact ram_hi _) (ram_pos hj).ne' (ωram j)

lemma off_rZero_adj {j : Fin L} (hj : j ≠ 0) : anti w.rZero (w.mode (ram j))ᴴ = 0 := by
  rw [w.mode_adj]
  exact w.rZero_off (by rw [abs_neg,abs_of_nonneg (ram_nn _)]; exact ram_hi _)
    (neg_ne_zero.mpr (ram_pos hj).ne') (by rw [ωneg,← map_pow,ωram,map_one])

lemma rAnn_car : CAR w.rAnn := by
  constructor
  · intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [rAnn,hi,hj,↓reduceIte]
    · exact w.anti_rZero
    · exact w.off_rZero hj
    · rw [anti_flip]; exact w.off_rZero hi
    · exact w.mode_zero (by linarith [ram_pos hi,ram_pos hj])
        (abs_lt.mpr (by constructor <;> linarith [ram_pos hi,ram_pos hj,ram_hi i,ram_hi j]))
        (by rw [ωram,ωram,mul_one])
  · intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [rAnn,hi,hj,↓reduceIte]
    · exact w.rZero_unit
    · rw [ite_eq_right (Ne.symm hj)]; exact w.off_rZero_adj hj
    · rw [anti_flip,← Matrix.conjTranspose_conjTranspose (w.mode (ram i)),anti_adj,
        w.off_rZero_adj hi,Matrix.conjTranspose_zero]
    · split
      · subst j; exact w.mode_unit _
      · rename_i h
        exact w.mode_orth (by simp) (by simpa [ram,Fin.ext_iff] using h)
          (abs_lt.mpr (by constructor <;> linarith [ram_nn i,ram_nn j,ram_hi i,ram_hi j]))
          (ωram i) (ωram j)

end Wire

end Thermal
