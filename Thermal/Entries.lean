module

public import Thermal.Blades

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]

def sram (S : Config L) (i : Fin L) : ℝ := if i ∈ S then -ram i else ram i

lemma sram_root (S : Config L) (i : Fin L) : ω L (sram S i) ^ (2*L) = 1 := by
  unfold sram
  split
  · rw [ωneg,← map_pow,ωram,map_one]
  exact ωram _

lemma root_sep {x : ℝ} (hx : ω L x ^ (2*L) = 1) (j : Fin L) :
    ω L x ≠ ω L (ns j) := by
  intro h
  rw [h,ωns] at hx
  norm_num at hx

def mixedCoeff (x : ℝ) (j : Fin L) : ℂ :=
  (ω L x / (L:ℂ)) * (ω L x - ω L (ns j))⁻¹

lemma mixedCoeff_x {x : ℝ} (hx : ω L x ^ (2*L) = 1) (j : Fin L) :
    anti ((chain L).mode x) (xAnn j)ᴴ = mixedCoeff x j • (1:OneOp L) := by
  let z := ω L (x + -ns j)
  have ht : z^(2*L) = -1 := by
    unfold z
    rw [ωadd,ωneg,mul_pow,hx,← map_pow,ωns]
    simp
  have hz : z ≠ 1 := fun h => by rw [h,one_pow] at ht; norm_num at ht
  have hg : ∑ i : Major L, z ^ i.val = (-2:ℂ) / (z-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => z^n),eq_div_iff (sub_ne_zero.mpr hz),
      geom_sum_mul,ht]
    norm_num
  have hd : 2*amp L * (2*amp L) = 2*(2*(L:ℂ))⁻¹ := by rw [← amp_sq]; ring

  rw [xAnn_star,sub_eq_add_neg,anti_addR,anti_smulR,mode_X,smul_smul,hd,
    show -((chain L).mode (-ns j)) = (-1:ℂ) • (chain L).mode (-ns j) by simp,
    anti_smulR,Wire.mode_anti,hg,smul_smul,← add_smul]
  congr 1
  have hu : z * ω L (ns j) = ω L x := by
    unfold z
    rw [ωadd,ωneg,mul_assoc,ωunit',mul_one]
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have he := sub_ne_zero.mpr (root_sep hx j)
  have hz1 := sub_ne_zero.mpr hz
  rw [mixedCoeff]
  field_simp
  linear_combination -hu

def overlapTable (S : Config L) : Matrix (Fin L) (Fin L) ℂ := Matrix.of fun i => mixedCoeff (sram S i)
def signedTable (S : Config L) (b : Bool) :=
  (overlapTable S).updateRow 0
    (ico • (mixedCoeff (L:=L) 0 + (signB b * Complex.I) • mixedCoeff (L:=L) L))

lemma flipped_zero (S : Config L) :
    flipped (chain L).rAnn S 0 =
      ico • ((chain L).mode 0 +
        (signB (decide ((0:Fin L) ∈ S)) * Complex.I) • (chain L).mode L) := by
  by_cases h : (0:Fin L) ∈ S <;>
    simp [flipped,turn,h,Wire.rAnn,Wire.rZero,Wire.mode_0,Wire.mode_L,signB,neg_smul]

lemma flipped_nz (S : Config L) {i : Fin L} (h : i ≠ 0) :
    flipped (chain L).rAnn S i = (chain L).mode (sram S i) := by
  by_cases hs : i ∈ S <;> simp [flipped,turn,hs,Wire.rAnn,h,sram,Wire.mode_adj]

lemma siteRate_signed (S : Config L) :
    siteRate S = ‖(signedTable S (decide (0 ∈ S))).det‖ := by
  apply siteRate_det
  intro i j
  by_cases hi : i = 0
  · subst i
    have hL : ω L L ^ (2*L) = 1 := by simp [ωend,pow_mul]
    have h0 : ω L 0 ^ (2*L) = 1 := by simp
    rw [flipped_zero,anti_smul,anti_add,anti_smul,mixedCoeff_x h0,mixedCoeff_x hL,
      signedTable,Matrix.updateRow_self,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,smul_smul,← add_smul,smul_smul]
  rw [flipped_nz S hi,mixedCoeff_x (sram_root S i),signedTable,Matrix.updateRow_ne hi]
  rfl

lemma table_insert (S : Config L) : overlapTable (insert 0 S) = overlapTable S := by
  ext i j
  by_cases h : i = 0
  · subst i
    simp [overlapTable,sram,ram]
  simp [overlapTable,sram,h]

lemma signed_add (S : Config L) :
    (signedTable S false).det + (signedTable S true).det =
      (Real.sqrt 2 : ℂ) * (overlapTable S).det := by
  have he : (overlapTable S).updateRow 0 (mixedCoeff 0) = overlapTable S := by
    ext i j
    by_cases hi : i = 0
    · subst i
      rw [Matrix.updateRow_self]
      simp [overlapTable,sram,ram]
    rw [Matrix.updateRow_ne hi]
  have hi : 2 * ico = (Real.sqrt 2:ℂ) := by
    rw [ico,← div_eq_mul_inv,div_eq_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne')]
    rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  simp only [signedTable,Matrix.det_updateRow_smul,Matrix.det_updateRow_add,he,signB,
    Bool.false_eq_true,ite_false,ite_true]
  rw [← hi]
  ring

def probabilityR (S : Config L) := siteRate S + siteRate (insert 0 S)

lemma prob_det (S : Config L) (hs : 0 ∉ S) :
    probabilityR S = Real.sqrt 2 * ‖(overlapTable S).det‖ := by
  have h1 : siteRate S = ‖(signedTable S false).det‖ := by
    rw [siteRate_signed,decide_eq_false hs]
  have h2 : siteRate (insert 0 S) = ‖(signedTable S true).det‖ := by
    rw [siteRate_signed,decide_eq_true (Finset.mem_insert_self _ _),signedTable,table_insert]; rfl
  have he := congrArg norm (signed_add S)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at he
  rw [probabilityR,h1,h2,← he]
  rcases parity_pair S hs with h|h
  · rw [h1,norm_eq_zero] at h; simp [h]
  rw [h2,norm_eq_zero] at h; simp [h]

end Thermal
