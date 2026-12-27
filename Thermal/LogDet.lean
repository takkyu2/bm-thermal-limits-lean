module

public import Thermal.Chord

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ}

def sineSum (x y : Fin L → ℝ) := ∑ i, ∑ j, logSin L (x i-y j)
def onCircle (x : Fin L → ℝ) := fun i => ω L (x i)

lemma intra_nz {x : Fin L → ℂ} (h : Function.Injective x) : intra x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact Finset.prod_ne_zero_iff.mpr fun j _ => by
    split
    · exact one_ne_zero
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h.ne (by assumption)))

lemma across_nz {x y : Fin L → ℂ} (h : ∀ i j, x i ≠ y j) : across x y ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h i j))

lemma log_intra (x : Fin L → ℝ) (h : Function.Injective (onCircle x)) :
    Real.log (intra (onCircle x)) = L*((L:ℝ)*Real.log 2 - Real.log 2) + sineSum x x := by
  rw [intra,Real.log_prod (Finset.prod_ne_zero_iff.mp (intra_nz h)),sineSum]
  suffices he : ∀ i, Real.log (∏ j, if i = j then 1 else ‖onCircle x i - onCircle x j‖) =
      (L:ℝ) * Real.log 2 - Real.log 2 + ∑ j, logSin L (x i-x j) by
    simp [he,Finset.sum_add_distrib,mul_sub]

  intro i
  rw [Real.log_prod (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp
    (intra_nz h) i (Finset.mem_univ _)))]
  have h1 (j : Fin L) :
      Real.log (if i=j then 1 else ‖onCircle x i-onCircle x j‖) =
      (Real.log 2 - if i=j then Real.log 2 else 0) + logSin L (x i-x j) := by
    split
    · subst j; simp
    · rw [sub_zero]; exact chord_log (h.ne (by assumption))
  simp only [h1,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

lemma log_across (x y : Fin L → ℝ) (h : ∀ i j, onCircle x i ≠ onCircle y j) :
    Real.log (across (onCircle x) (onCircle y)) = L*((L:ℝ)*Real.log 2) + sineSum x y := by
  rw [across,Real.log_prod (Finset.prod_ne_zero_iff.mp (across_nz h)),sineSum]
  have he (i : Fin L) :
      Real.log (∏ j, ‖onCircle x i - onCircle y j‖) =
        (L:ℝ)*Real.log 2 + ∑ j, logSin L (x i-y j) := by
    rw [Real.log_prod (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp
      (across_nz h) i (Finset.mem_univ _)))]
    simp [fun j => chord_log (x:=x i) (y:=y j) (h i j),onCircle,Finset.sum_add_distrib]
  simp [he,Finset.sum_add_distrib]

lemma log_kernel (x y : Fin L → ℝ) (hx : Function.Injective (onCircle x))
    (hy : Function.Injective (onCircle y)) (h : ∀ i j, onCircle x i ≠ onCircle y j) :
    Real.log ‖(kernelC (onCircle x) (onCircle y)).det‖ =
      -L*Real.log 2 + (sineSum x x + sineSum y y)/2 - sineSum x y := by
  have hh := congrArg Real.log (cauchy_sq _ _ h)
  rw [Real.log_pow,Real.log_div (mul_ne_zero (intra_nz hx) (intra_nz hy))
    (pow_ne_zero _ (across_nz h)),Real.log_mul (intra_nz hx) (intra_nz hy),
    Real.log_pow,log_intra x hx,log_intra y hy,log_across x y h] at hh
  push_cast at hh
  linarith

variable [NeZero L]
omit [NeZero L] in
lemma overlap_norm (S : Config L) :
    ‖(overlapTable S).det‖ =
      ((L:ℝ)⁻¹)^L * ‖(kernelC (onCircle (sram S)) (onCircle ns)).det‖ := by
  have hh : overlapTable S = Matrix.of fun i j =>
      (ω L (sram S i)/(L:ℂ)) * kernelC (onCircle (sram S)) (onCircle ns) i j := rfl
  rw [hh,Matrix.det_mul_column,norm_mul]
  simp

lemma prob_pos (S : Config L) (hs : 0 ∉ S) : 0 < probabilityR S := by
  rw [prob_det S hs,overlap_norm]
  have h : ∀ i j, onCircle (sram S) i ≠ onCircle ns j := fun i j => root_sep (sram_root S i) j
  have he := (cauchy_sq _ _ h).trans_ne (div_ne_zero
    (mul_ne_zero (intra_nz (roots_r S)) (intra_nz (roots_ns (L:=L)))) (pow_ne_zero _ (across_nz h)))
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos (pow_pos (inv_pos.mpr (Lpos L)) _)
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun hz => he (by rw [hz];norm_num)))))

lemma log_prob (S : Config L) (hs : 0 ∉ S) :
    Real.log (probabilityR S) =
      Real.log (Real.sqrt 2) - L*Real.log (2*L) +
      (sineSum (sram S) (sram S) + sineSum (@ns L) ns)/2 - sineSum (sram S) ns := by
  have hp := (prob_pos S hs).ne'
  rw [prob_det S hs,overlap_norm] at hp ⊢
  have hh := right_ne_zero_of_mul hp
  rw [Real.log_mul (left_ne_zero_of_mul hp) hh,
    Real.log_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh),
    Real.log_pow,Real.log_inv,log_kernel (sram S) ns (roots_r S) roots_ns
      (fun i j => root_sep (sram_root S i) j),Real.log_mul (by norm_num) (Lpos L).ne']
  ring

end Thermal
