module

public import Thermal.Stage

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {L : ℕ} {H P : Op ι} {C : ℝ}

lemma total_by_contact (hH : H.IsHermitian) (hP : P.IsHermitian)
    (hc : ‖comm P (comm H P)‖ ≤ C) (β : ℝ) :
    (table H P).opt β 1 ≤ Real.pi/2 * C := by
  have hf := frame_modes hH
  have hu : (table H P).P.IsHermitian := by
    change ((modes H).2ᴴ * P * (modes H).2)ᴴ = _
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hP.eq,← Matrix.mul_assoc]
    rfl
  have he : comm (table H P).P (comm (energy (table H P).E) (table H P).P) =
      (table H (comm P (comm H P))).P := by
    simp only [table,conjugate_comm _ hf.right,hf.diag]
  rw [Table.opt,response,Table.current,raw_contact β _ _ hu,he,
    div_le_iff₀ (Z_pos _ _)]
  exact raw_le β _ _ _ ((table_P_bound hH _).trans hc)

lemma jump_square (a : Cuts L) (x y : Row L) :
    ((↑(scalarP a 1 x - scalarP a 1 y):ℂ)^2) * quantum a x y = quantum a x y := by
  rw [quantum,Matrix.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : a i
  · simp only [Bool.false_eq_true,ite_false,drive,Matrix.sum_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [permOp,Matrix.of_apply]
    by_cases he : x = toggle i c y
    · rw [ite_eq_left he,he,phase_jump a 1 i c y h]
      cases h₀ : parity (y i) <;> simp [sg]
    simp [he]
  simp

lemma row_contact (a : Cuts L) (V : Row L → ℝ) :
    comm (ringP a) (comm (energy V - quantum a) (ringP a)) = quantum a := by
  have he (A B : Op (Row L)) : comm A B = -comm B A := by rw [comm,comm,neg_sub]
  ext x y
  rw [ringP,gap_entry,he,Matrix.neg_apply,gap_entry,Matrix.sub_apply]
  by_cases h : x = y
  · subst x
    have hq := jump_square a y y
    simpa using hq
  rw [energy,Matrix.diagonal_apply_ne _ h,zero_sub]
  linear_combination jump_square a x y

lemma segment_estimate (a : Cuts L) (V : Row L → ℝ) {β : ℝ} (hb : 0 < β) :
    let ν := (table (energy V - quantum a) (ringP a)).light β
    (∫ x, (x^2)⁻¹ ∂(ν:Measure ℝ)) ≤ Real.pi*β*(L:ℝ)^2 ∧
      mass ν univ ≤ 2*Real.pi*L := by
  have hh := (herm_energy V).sub (quantum_herm a)
  have hp : ‖ringP a‖ ≤ L := by
    apply energy_norm (by positivity)
    intro x
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Pi.one_apply,one_mul]
    exact (Finset.sum_le_sum (s := Finset.univ) fun _ _ => right_bound _ _).trans_eq (by simp)
  dsimp only
  rw [Table.integral _ hb,Table.light_mass _ hb,indicator_univ]
  refine ⟨Table.inv_moment _ hb ((table_P_bound hh _).trans hp),?_⟩
  have he : ‖comm (ringP a) (comm (energy V - quantum a) (ringP a))‖ ≤ 4 * L := by
    rw [row_contact]; exact quantum_bound a
  exact (total_by_contact hh (ringP_herm a) he β).trans_eq (by ring)

end Thermal
