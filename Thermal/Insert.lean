module

public import Thermal.Statement
public import Thermal.Patch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {ι S A T : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {r : ℕ} [Fintype S] [Fintype A] [DecidableEq S] [Fintype T] [DecidableEq T]
  (M : LocalBox A S ι r)

omit [DecidableEq S] [Fintype A] in
lemma LocalBox.part_pos (β : ℝ) (τ : S → A) : 0 < M.part β τ := Z_pos β _

lemma LocalBox.total_pos [Nonempty A] (β : ℝ) : 0 < M.total β :=
  Finset.sum_pos (fun τ _ => M.part_pos β τ) Finset.univ_nonempty

lemma cost_pos [Nonempty A] (β : ℝ) : 0 < cost A T r β := by unfold cost; positivity

/-- Uniform patch insertion with optional nonnegative weighting of the exterior. -/
theorem insertion [DecidableEq A] (β : ℝ) (hβ : 0 < β) (e : T ↪ S) (w : T → A)
    (g : (S → A) → ℝ) (hg : ∀ τ, 0 ≤ g τ)
    (ho : ∀ τ, g (Function.extend e w τ) = g τ) :
    ∑ τ, M.part β τ * g τ ≤ cost A T r β *
      ∑ τ, M.part β τ * g τ * (if τ ∘ e = w then (1:ℝ) else 0) := by
  apply weight_insert _ (fun τ => (M.part_pos β τ).le) _ _ _ (Real.exp_pos _).le _ _ hg ho
  intro τ
  have h (x : S) (hx : x ∉ Finset.univ.map e) : τ x = Function.extend e w τ x := by
    apply (Function.extend_apply' w τ x ?_).symm
    simpa [Finset.mem_map] using hx
  simpa only [LocalBox.part,Finset.card_map,Finset.card_univ] using
    M.partition_bound β hβ τ _ _ h

end Thermal
