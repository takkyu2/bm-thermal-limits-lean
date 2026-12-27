module

public import Thermal.Statement
public import Thermal.Mass
public import Thermal.Product

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma Table.entry (Y : Table ι) (i j : ι) :
    Y.current i j = Complex.I * ((Y.E i - Y.E j : ℝ) : ℂ) * Y.P i j := by
  rw [Table.current,Matrix.smul_apply,smul_eq_mul,gap_entry,mul_assoc]

lemma Table.mix_current (Y : κ → Table ι) :
    (mix Y).current = Matrix.blockDiagonal (fun k => (Y k).current) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [entry,Matrix.blockDiagonal_apply]
  by_cases he : k = l
  · subst l
    simp [mix,Matrix.blockDiagonal_apply,entry]
  · simp [mix,Matrix.blockDiagonal_apply,he]

omit [DecidableEq ι] in
lemma Table.mix_partition (Y : κ → Table ι) (β : ℝ) :
    Z β (mix Y).E = ∑ k, Z β (Y k).E := by
  simp only [Z,mix,Fintype.sum_prod_type_right]

lemma Table.mix_raw (Y : κ → Table ι) (β : ℝ) (f : ℝ → ℝ) :
    raw β (mix Y).E (mix Y).current f = ∑ k, raw β (Y k).E (Y k).current f := by
  rw [mix_current]
  simp only [raw, Fintype.sum_prod_type_right,Matrix.blockDiagonal_apply,mix]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ h
    simp [Ne.symm h]
  · simp

lemma Table.mix_opt [Nonempty ι] (Y : κ → Table ι) (β : ℝ) (f : ℝ → ℝ) :
    (mix Y).opt β f = (∑ k, Z β (Y k).E * (Y k).opt β f) / ∑ k, Z β (Y k).E := by
  unfold opt response
  rw [mix_partition,mix_raw]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_div_cancel₀ _ (Z_pos β _).ne']

lemma Table.sum_current (A : Table ι) (B : Table κ) :
    (A.sum B).current = plusJ A.current B.current := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [entry,sum,plusE,plusJ,Matrix.of_apply]
  by_cases he : i = j <;> by_cases h : k = l <;>
    simp [he,h]

lemma Table.sum_opt [Nonempty ι] [Nonempty κ] (A : Table ι) (B : Table κ) (β : ℝ) (f : ℝ → ℝ) :
    (A.sum B).opt β f = A.opt β f + B.opt β f := by
  unfold opt
  rw [sum_current]
  exact tensor_response β A.E B.E _ _ _

lemma Table.dark_opt (E : ι → ℝ) (β : ℝ) (f : ℝ → ℝ) : (dark E).opt β f = 0 := by
  simp [opt,dark,current,comm,response_zero]

lemma Table.copies_opt [Nonempty ι] (A : Table ι) (β : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    (A.copies n).opt β f = n * A.opt β f := by
  induction n with
  | zero => simp [copies,dark_opt]
  | succ n ih =>
    rw [copies,sum_opt,ih,Nat.cast_succ]
    ring

lemma Table.light_mass [Nonempty ι] (A : Table ι) {β : ℝ} (hb : 0 < β) (s : Set ℝ) :
    mass (A.light β) s = A.opt β (s.indicator 1) := by
  rw [light, mass_scale _ _ (inv_nonneg.mpr (Z_pos β _).le),lines_val _ hb,opt,response,
    div_eq_inv_mul]

end Thermal
