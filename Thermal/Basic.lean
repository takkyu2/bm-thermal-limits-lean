module

public import Thermal.Statement
public import Thermal.Gibbs

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] {L : ℕ}

omit [Fintype ι] in
lemma herm_energy (E : ι → ℝ) : (energy E).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun i => by simp [IsSelfAdjoint]

omit [Fintype ι] [DecidableEq ι] in
lemma herm_sum (s : Finset κ) {v : κ → Op ι} (h : ∀ k ∈ s, (v k).IsHermitian) :
    (∑ k ∈ s, v k).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl h

omit [Fintype ι] in
lemma energy_sub (E D : ι → ℝ) : energy E - energy D = energy (fun i => E i - D i) := by
  simp [energy,Matrix.diagonal_sub]

omit [Fintype ι] in
lemma energy_add (E D : ι → ℝ) : energy E + energy D = energy (fun i => E i + D i) := by
  simp [energy,Matrix.diagonal_add]

omit [Fintype ι] in
lemma energy_sum (s : Finset κ) (E : κ → ι → ℝ) :
    (∑ k ∈ s, energy (E k)) = energy fun i => ∑ k ∈ s, E k i := by
  ext i j
  by_cases h : i = j <;> simp [h,energy,Matrix.sum_apply]

lemma energy_norm {r : ℝ} (hr : 0 ≤ r) (E : ι → ℝ) (h : ∀ i, |E i| ≤ r) : ‖energy E‖ ≤ r := by
  rw [energy,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hr]
  simpa using h

lemma change_twice (s : Spin) (c : Color) : changeSpin (changeSpin s c) c = s := by
  funext d
  by_cases h : d = c <;> simp [changeSpin,h]

lemma toggle_twice (i : Fin L) (c : Color) : Function.Involutive (toggle i c) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [toggle,h,change_twice]

omit [Fintype ι] in
lemma perm_herm {w : ι → ι} (h : Function.Involutive w) : (permOp w).IsHermitian := by
  ext i j
  have : j = w i ↔ i = w j := by
    constructor <;> intro he <;> subst_vars <;> rw [h]
  simp [permOp,Matrix.conjTranspose_apply,this]

lemma perm_mul (v w : ι → ι) : permOp v * permOp w = permOp (v ∘ w) := by
  ext i j
  simp [Matrix.mul_apply,permOp,mul_ite]

lemma perm_square {w : ι → ι} (h : Function.Involutive w) : permOp w * permOp w = 1 := by
  rw [perm_mul]
  ext i j
  simp [permOp,h j,Matrix.one_apply]

lemma perm_norm [Nonempty ι] {w : ι → ι} (h : Function.Involutive w) : ‖permOp w‖ = 1 :=
  unit_norm ((congrArg (· * permOp w) (perm_herm h).eq).trans (perm_square h))

lemma drive_norm (i : Fin L) : ‖drive i‖ ≤ 4 := by
  apply (norm_sum_le _ _).trans
  simp [perm_norm (toggle_twice _ _),Color]

lemma drive_herm (i : Fin L) : (drive i).IsHermitian :=
  herm_sum _ fun c _ => perm_herm (toggle_twice i c)

lemma quantum_herm (a : Cuts L) : (quantum a).IsHermitian := by
  refine herm_sum _ fun i _ => ?_
  by_cases h : a i
  · simp [h,Matrix.IsHermitian]
  · simp [h,drive_herm]

lemma ringH_herm [NeZero L] (μ : ℝ) (a : Cuts L) : (ringH μ a).IsHermitian :=
  (herm_energy _).sub (quantum_herm a)

lemma ringP_herm (a : Cuts L) : (ringP a).IsHermitian := herm_energy _

end Thermal
