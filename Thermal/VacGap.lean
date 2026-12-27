module

public import Thermal.ManyEnergy

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]
def arc (L : ℕ) := Real.pi/(2*L)
lemma arc_pos (L : ℕ) [NeZero L] : 0 < arc L :=
  div_pos Real.pi_pos (mul_pos (by norm_num) (Lpos L))
lemma arc_le (L : ℕ) [NeZero L] : arc L ≤ Real.pi/2 := by
  unfold arc
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  have h : (1:ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  linarith
lemma sin_arc (L : ℕ) [NeZero L] : 0 < Real.sin (arc L) :=
  Real.sin_pos_of_pos_of_lt_pi (arc_pos _) (by linarith [arc_le L,Real.pi_pos])

lemma angle_arc (L : ℕ) (x : ℝ) : angle L x = 2*x*arc L := by
  unfold angle arc
  ring
lemma arc_len (L : ℕ) [NeZero L] : 2 * L * arc L = Real.pi := by
  have := Lpos L
  unfold arc
  field_simp

lemma sum_sine (b : ℝ) :
    (∑ j : Fin L, Real.sin (angle L (j.val + b))) * Real.sin (arc L)
      = Real.cos ((2*b-1)*arc L) := by
  let f (j : ℕ) := Real.cos ((2*(j+b)-1)*arc L)
  have he (j : ℕ) : Real.sin (angle L (j + b)) * Real.sin (arc L) =
      (f j - f (j+1))/2 := by
    rw [angle_arc]
    unfold f
    rw [show (2*((j:ℝ)+b)-1)*arc L = 2*(j+b)*arc L - arc L by ring,
      show (2*(((j+1:ℕ):ℝ)+b)-1)*arc L = 2*(j+b)*arc L + arc L by push_cast; ring,
      Real.cos_sub,Real.cos_add]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.sin (angle L (j+b))),Finset.sum_mul]
  simp only [he,← Finset.sum_div,Finset.sum_range_sub']
  have hf : f L = -f 0 := by
    unfold f
    rw [show (2*((L:ℝ)+b)-1)*arc L = (2*((0:ℕ)+b)-1)*arc L+Real.pi by
          push_cast; linear_combination arc_len L,Real.cos_add_pi]
  rw [hf]
  simp only [f,Nat.cast_zero,zero_add]
  ring

lemma vacuum_difference (L : ℕ) [NeZero L] :
    E0 (@ram L) - E0 (@ns L) = 2 * Real.tan (arc L/2) := by
  have ht (f : Fin L → ℝ) : E0 f = -2 * ∑ j, Real.sin (angle L (f j)) := by
    rw [E0,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Wire.disp]; ring
  have hR := sum_sine (L := L) 0
  have hN := sum_sine (L := L) (1/2)
  norm_num at hN hR
  have hc : 0 < Real.cos (arc L/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [arc_pos L,Real.pi_pos],by linarith [arc_le L,Real.pi_pos]⟩
  have ha : Real.sin (arc L) * Real.tan (arc L/2) = 1 - Real.cos (arc L) := by
    have h : 2*(arc L/2) = arc L := by ring
    rw [Real.tan_eq_sin_div_cos,← h,Real.sin_two_mul,Real.cos_two_mul]
    rw [h]
    field_simp
    linear_combination 2 * Real.sin_sq_add_cos_sq (arc L/2)
  rw [ht,ht]
  unfold ram ns
  apply mul_right_cancel₀ (sin_arc L).ne'
  linarith

lemma gap_eq (S : Config L) :
    gapR L S = 2*Real.tan (arc L/2) + ∑ j ∈ S, Wire.disp L (ram j) := by
  rw [gapR,ramE,nsE,← vacuum_difference]
  ring
lemma gap_positive (S : Config L) : 0 < gapR L S := by
  rw [gap_eq]
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two
    (half_pos (arc_pos L)) (by linarith [arc_le L,Real.pi_pos])))
    (Finset.sum_nonneg fun j _ => disp_nn (ram_nn _) (ram_hi _).le)
lemma omegaR_pos (S : QuadSet L) : 0 < omegaR S :=
  Finset.sum_pos (fun _ _ => gap_positive _) Finset.univ_nonempty

end Thermal
