module

public import Thermal.Bounds
public import Thermal.Moment
public import Thermal.Insert

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι S A : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} [Fintype S]

namespace LocalBox
variable (M : LocalBox A S ι r) (τ : S → A)

lemma raw_mass (β : ℝ) :
    raw β (M.block τ).E ((M.block τ).J 1) 1 ≤
      Real.pi / 2 * ((r:ℝ)^4 * Fintype.card S) * M.part β τ := by
  rw [(M.word τ).velocity,raw_contact β _ _ (M.word τ).self]
  exact raw_le _ _ _ _ (M.contact_bound τ)

lemma raw_two (β : ℝ) :
    raw β (M.block τ).E ((M.block τ).J 1) (fun x => x^2) ≤
      Real.pi / 2 * (8*(r:ℝ)^8 * Fintype.card S) * M.part β τ := by
  have hj : ((M.block τ).J 1).IsHermitian := by
    rw [(M.word τ).velocity]
    exact herm_vel _ _ (M.word τ).self
  rw [raw_second β _ _ hj]
  exact raw_le _ _ _ _ (M.double_bound τ)

variable [Nonempty ι] [Fintype A] [Nonempty A] [DecidableEq S] [Nonempty S]

omit [Nonempty A] [Nonempty S] in
lemma avg_raw (β : ℝ) (f : ℝ → ℝ) :
    M.avg β f = (∑ σ, raw β (M.block σ).E ((M.block σ).J 1) f) /
      (M.total β * Fintype.card S) := by
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Probe.opt,response,part,mul_div_cancel₀ _ (Z_pos β _).ne']

lemma avg_bound (β C : ℝ) (f : ℝ → ℝ)
    (h : ∀ σ, raw β (M.block σ).E ((M.block σ).J 1) f ≤
      Real.pi / 2 * (C * Fintype.card S) * M.part β σ) :
    M.avg β f ≤ Real.pi / 2 * C := by
  rw [avg_raw,div_le_iff₀ (mul_pos (M.total_pos β) (by positivity))]
  apply (Finset.sum_le_sum (fun σ _ => h σ)).trans
  rw [← Finset.mul_sum, ← total]
  exact le_of_eq (by ring)

lemma moments (β : ℝ) :
    M.avg β 1 ≤ Real.pi / 2 * (r:ℝ)^4 ∧
    M.avg β (fun x => x^2) ≤ Real.pi / 2 * (8*(r:ℝ)^8) :=
  ⟨M.avg_bound _ _ _ (fun σ => M.raw_mass σ β),
   M.avg_bound _ _ _ (fun σ => M.raw_two σ β)⟩

end LocalBox

end Thermal
