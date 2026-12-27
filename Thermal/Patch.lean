module

public import Thermal.Words
public import Thermal.Gibbs

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι S A T : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

lemma sparse_norm {α M : Type} [Fintype α] [SeminormedAddCommGroup M]
    (f : α → M) (s : Finset α) {R C : ℝ} (hc : 0 ≤ C)
    (hs : (s.card : ℝ) ≤ R) (hz : ∀ i, i ∉ s → f i = 0)
    (hf : ∀ i, ‖f i‖ ≤ C) : ‖∑ i, f i‖ ≤ R*C := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ => hz i)]
  calc
    _ ≤ ∑ _i ∈ s, C := norm_sum_le_of_le _ (fun i _ => hf i)
    _ = (s.card : ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hc

lemma norm_comm (A B : Op ι) : ‖comm A B‖ ≤ 2*‖A‖*‖B‖ := by
  unfold comm
  apply (norm_sub_le _ _).trans
  nlinarith [norm_mul_le A B,norm_mul_le B A]

namespace LocalBox

variable [Fintype S] [Nonempty ι] (M : LocalBox A S ι r)

def phys (τ : S → A) := M.frame τ * energy (M.block τ).E * (M.frame τ)ᴴ

lemma perturb (τ σ : S → A) (p : Finset S) (h : ∀ x, x ∉ p → τ x = σ x) :
    ‖M.phys τ - M.phys σ‖ ≤ p.card * (r:ℝ) * (2*r) := by
  let V (a : S → A) (u : Fin M.m) :=
    M.frame a * (M.word a).H u * (M.frame a)ᴴ
  have eq (a : S → A) : M.phys a = ∑ u, V a u := by
    rw [phys,(M.word a).zero,Matrix.mul_sum,Matrix.sum_mul]
  rw [eq,eq,← Finset.sum_sub_distrib]
  apply sparse_norm _ (p.biUnion M.touch) (by positivity)
  · exact_mod_cast Finset.card_biUnion_le_card_mul p M.touch r (fun x _ => M.degree x)
  · intro u hu
    refine sub_eq_zero.mpr (M.localLabel τ σ u (fun x hx => h x ?_))
    exact fun hp => hu (Finset.mem_biUnion.mpr ⟨x,hp,hx⟩)
  · intro u
    have hb (a : S → A) : ‖V a u‖ ≤ (r : ℝ) :=
      (rotate_bound (M.ortho a) _).trans (M.bounded a u)
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))

lemma partition_bound (β : ℝ) (hβ : 0 < β) (τ σ : S → A) (p : Finset S)
    (h : ∀ x, x ∉ p → τ x = σ x) :
    Z β (M.block τ).E ≤ Real.exp (β * (p.card * (r:ℝ) * (2*r))) * Z β (M.block σ).E := by
  let U := (M.frame τ)ᴴ * M.frame σ
  apply gibbs_compare β _ hβ _ _ U
  · simp only [U,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.frame τ), M.onto, Matrix.one_mul, M.ortho]
  · simp only [U,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.frame σ), M.onto, Matrix.one_mul, M.ortho]
  · have hU : ((M.frame τ)ᴴ)ᴴ * (M.frame τ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose, M.onto]
    refine le_trans ?_ ((rotate_bound hU _).trans (M.perturb τ σ p h))
    rw [Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul]
    simp only [phys,U,Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc,M.ortho,Matrix.one_mul]
    simp only [Matrix.mul_assoc, M.ortho,Matrix.mul_one]
    exact le_rfl
end LocalBox

section
variable {α γ : Type} [Fintype α] [Fintype γ]

lemma inject_sum (f : γ → ℝ) (hf : ∀ i, 0 ≤ f i) (e : α → γ) (h : Function.Injective e) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  let g : α ↪ γ := ⟨e,h⟩
  change ∑ i, f (g i) ≤ _
  rw [← Finset.sum_map Finset.univ g f]
  exact Finset.sum_le_univ_sum_of_nonneg hf
end

/-- Sum form, also valid with any exterior conditioning event. -/
lemma weight_insert [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
    (z : (S → A) → ℝ) (hz : ∀ τ, 0 ≤ z τ) (e : T ↪ S) (w : T → A)
    (C : ℝ) (hc : 0 ≤ C) (h : ∀ τ, z τ ≤ C * z (Function.extend e w τ))
    (g : (S → A) → ℝ) (hg : ∀ τ, 0 ≤ g τ)
    (ho : ∀ τ, g (Function.extend e w τ) = g τ) :
    ∑ τ, z τ * g τ ≤ Fintype.card (T → A) * C *
      ∑ τ, z τ * g τ * (if τ ∘ e = w then (1:ℝ) else 0) := by
  classical
  let m := fun τ : S → A => (τ ∘ e, Function.extend e w τ)
  have hm : Function.Injective m := by
    intro τ σ he
    funext x
    by_cases hx : ∃ t, e t = x
    · obtain ⟨t,rfl⟩ := hx
      exact congrFun (congrArg Prod.fst he) t
    · have := congrFun (congrArg Prod.snd he) x
      simpa [m,Function.extend_apply' _ _ x hx] using this
  let f := fun y : (T → A) × (S → A) =>
    z y.2 * g y.2 * if y.2 ∘ e = w then (1:ℝ) else 0
  calc
    _ ≤ ∑ τ, C * f (m τ) := by
      refine Finset.sum_le_sum fun τ _ => ?_
      have hp : (Function.extend e w τ) ∘ e = w := funext (e.injective.extend_apply _ _)
      simp only [f,m,hp,ite_true,ho,mul_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h τ) (hg τ)
    _ ≤ C * ∑ y, f y := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (inject_sum f ?_ m hm) hc
      intro y
      unfold f
      split <;> exact mul_nonneg (mul_nonneg (hz _) (hg _)) (by norm_num)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      let a := ∑ τ, z τ * g τ * (if τ ∘ e = w then (1:ℝ) else 0)
      change C * ∑ _ : T → A, a = Fintype.card (T → A) * C * a
      rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
      ring

end Thermal
