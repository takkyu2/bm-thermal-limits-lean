module

public import Thermal.Split
public import Thermal.Insert

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {ι κ S T A I V : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] [Fintype T] [Fintype V]

lemma copies (P : Probe S ι) (B : Probe T κ) (e : I → T ↪ S)
    (hd : ∀ i j, i ≠ j → ∀ t u, e i t ≠ e j u)
    (β : ℝ) (hβ : 0 < β) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (q : I → Prop) [DecidablePred q] (hq : ∀ i, q i → Splits P B (e i))
    (s : Finset I) (a : S → ℝ) (ha : ∀ i ∈ s, ∀ t, a (e i t) = 1) :
    ∑ i ∈ s, ((if q i then (1:ℝ) else 0) * B.opt β 1 f) ≤ P.opt β a f := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    rw [Finset.sum_empty]
    exact response_nonneg hβ P.E (P.J a) hf
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    by_cases h : q i
    · rw [ite_eq_left h,one_mul,(hq i h).remove β f a (ha i (Finset.mem_insert_self _ _))]
      refine add_le_add le_rfl (ih _ ?_)
      intro j hj t
      have hm : e j t ∉ Finset.univ.map (e i) := by
        rintro he
        obtain ⟨u,_,hu⟩ := Finset.mem_map.mp he
        exact hd i j (by rintro rfl; contradiction) u t hu
      simp [off,hm,ha j (Finset.mem_insert_of_mem hj) t]
    · rw [ite_eq_right h, zero_mul,zero_add]
      exact ih a (fun j hj => ha j (Finset.mem_insert_of_mem hj))

variable [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
  [DecidableEq A] [DecidableEq V] {r : ℕ} [Fintype I]

/-- Expected line intensity. Neither simultaneous product bases nor statistical
independence of the patches enter the assumptions. -/
theorem packed (M : LocalBox A S ι r) (B : Probe T κ)
    (e : I → T ↪ S) (p : I → V ↪ S) (w : V → A)
    (hd : ∀ i j, i ≠ j → ∀ t u, e i t ≠ e j u)
    (hs : ∀ τ i, τ ∘ p i = w → Splits (M.block τ) B (e i))
    (β : ℝ) (hβ : 0 < β) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    Fintype.card I * B.opt β 1 f / (Fintype.card S * cost A V r β) ≤ M.avg β f := by
  let b := B.opt β 1 f
  let a := cost A V r β
  let mask (τ : S → A) (i : I) := if τ ∘ p i = w then (1:ℝ) else 0
  have hb : 0 ≤ b := response_nonneg hβ B.E _ hf
  have ha : 0 < a := cost_pos β
  have hz := M.total_pos β
  have hi (i : I) : M.total β ≤ a * ∑ τ, M.part β τ * mask τ i := by
    simpa only [mul_one,mask,a,LocalBox.total] using
      insertion M β hβ (p i) w (fun _ => 1) (fun _ => zero_le_one) (fun _ => rfl)
  have hu (τ : S → A) : ∑ i, mask τ i * b ≤ (M.block τ).opt β 1 f :=
    copies (M.block τ) B e hd β hβ f hf (fun i => τ ∘ p i = w) (hs τ)
      Finset.univ 1 (fun _ _ _ => rfl)
  have aux : (Fintype.card I:ℝ) * b * M.total β ≤
      a * ∑ τ, M.part β τ * (M.block τ).opt β 1 f := by
    calc
      _ = ∑ _i : I, b * M.total β := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
      _ ≤ ∑ i : I, b * (a * ∑ τ, M.part β τ * mask τ i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) hb
      _ = a * ∑ τ, M.part β τ * ∑ i, mask τ i * b := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro τ _
        apply Finset.sum_congr rfl
        intros
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ =>
        mul_le_mul_of_nonneg_left (hu τ) (M.part_pos β τ).le) ha.le
  have hv : 0 < (Fintype.card S : ℝ) := by positivity
  change _ * b / (_ * a) ≤ _ / _
  rw [div_le_div_iff₀ (mul_pos hv ha) (mul_pos hz hv)]
  convert mul_le_mul_of_nonneg_right aux hv.le using 1 <;> ring

end Thermal
