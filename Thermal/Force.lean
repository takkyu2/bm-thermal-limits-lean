module

public import Thermal.RowBounds
public import Thermal.Insert

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} {μ β : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma energy_compare {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (hβ : 0 < β)
    {c : ℝ} (h : ‖A-B‖ ≤ c) :
    Z β (modes A).1 ≤ Real.exp (β*c) * Z β (modes B).1 := by
  let U := (modes A).2
  let V := (modes B).2
  have hu : Frame A (modes A).1 U := frame_modes ha
  have hv : Frame B (modes B).1 V := frame_modes hb
  apply gibbs_compare β _ hβ _ _ (Uᴴ * V)
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U,hu.right,Matrix.one_mul,hv.left]
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V,hv.right,Matrix.one_mul,hu.left]
  · have he : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,hu.right]
    refine le_trans ?_ ((rotate_bound he _).trans h)
    have ek : Uᴴ * V * energy (modes B).1 * (Uᴴ * V)ᴴ = Uᴴ * B * U := by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,
        Matrix.mul_assoc Uᴴ V,Matrix.mul_assoc Uᴴ,← hv.recover]
    rw [ek, Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,hu.diag]

def yes (p : Prop) : ℝ := by classical exact if p then 1 else 0

@[simp] lemma yes_of {p : Prop} (h : p) : yes p = 1 := by simp [yes,h]
@[simp] lemma yes_neg {p : Prop} (h : ¬p) : yes p = 0 := by simp [yes,h]
lemma yes_nn (p : Prop) : 0 ≤ yes p := by unfold yes; split <;> norm_num
lemma yes_le (p : Prop) : yes p ≤ 1 := by unfold yes; split <;> norm_num
lemma yes_mono {p q : Prop} (h : p → q) : yes p ≤ yes q := by
  by_cases hp : p
  · rw [yes_of (h hp)]
    exact yes_le _
  · rw [yes_neg hp]
    exact yes_nn _

def chance (β : ℝ) (n : ℕ) :=
  (((Fintype.card Bit:ℝ)^n) * Real.exp (β * (n * 68)))⁻¹

lemma chance_pos (β : ℝ) (n : ℕ) : 0 < chance β n := by
  have hc : 0 < Fintype.card Bit := Fintype.card_pos
  unfold chance
  positivity

lemma chance_le (hβ : 0 < β) (n : ℕ) : chance β n ≤ 1 := by
  have hc : (1:ℝ) ≤ Fintype.card Bit := by exact_mod_cast Fintype.card_pos (α := Bit)
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc)
    (Real.one_le_exp (by positivity))

variable [NeZero L]

lemma thermal_insert (hμ : InWindow μ) (hβ : 0 < β) {T : Type} [Fintype T] [DecidableEq T]
    (e : T ↪ Fin L) (w : T → Bit) (g : Label L → ℝ) (hg : ∀ z, 0 ≤ g z)
    (ho : ∀ z, g (Function.extend e w z) = g z) :
    chance β (Fintype.card T) * (distM μ β L).avg g ≤
      (distM μ β L).avg (fun z => g z * yes (z ∘ e = w)) := by
  let C := Real.exp (β * (Fintype.card T * 68))
  have h (z : Label L) : labelW μ β z ≤ C * labelW μ β (Function.extend e w z) := by
    have hk (i : Fin L) (hi : i ∉ Finset.univ.map e) : z i = Function.extend e w z i :=
      (Function.extend_apply' w z i (by simpa [Finset.mem_map] using hi)).symm
    have hc := held_diff hμ z _ _ hk
    rw [Finset.card_map,Finset.card_univ] at hc
    exact energy_compare (held_herm μ z) (held_herm μ _) hβ hc
  have h0 := weight_insert _ (fun z => (labelW_pos μ β z).le) e w C (Real.exp_pos _).le h g hg ho
  rw [Fintype.card_fun,Nat.cast_pow] at h0
  rw [distM,Law.ratio,Law.ratio,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => (labelW_pos μ β i).le)
  rw [chance,inv_mul_le_iff₀ (by positivity)]
  have y (p : Prop) [Decidable p] : (if p then (1:ℝ) else 0) = yes p := by
    by_cases h : p <;> simp [h]
  simpa only [C,← mul_assoc,y] using h0

lemma patch_prob (hμ : InWindow μ) (hβ : 0 < β) {T : Type} [Fintype T] [DecidableEq T]
    (e : T ↪ Fin L) (w : T → Bit) :
    chance β (Fintype.card T) ≤ (distM μ β L).avg fun z => yes (z ∘ e = w) := by
  simpa only [Law.const,mul_one,one_mul] using
    thermal_insert hμ hβ e w (fun _ => 1) (fun _ => zero_le_one) (fun _ => rfl)

def clear (z : Label L) (s : Finset (Fin L)) := ∀ i ∈ s, bad z i = false

def decayM (β : ℝ) := 1 - chance β 1
lemma decay_nonneg (hb : 0 < β) : 0 ≤ decayM β := sub_nonneg.mpr (chance_le hb _)
lemma decay_lt (β : ℝ) : decayM β < 1 := sub_lt_self _ (chance_pos _ _)

lemma no_defect (hμ : InWindow μ) (hβ : 0 < β) (s : Finset (Fin L)) :
    (distM μ β L).avg (fun z => yes (clear z s)) ≤ decayM β ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [clear]
  | @insert i s hi ih =>
    let e : Unit ↪ Fin L := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
    let w : Unit → Bit := fun _ => (true,fun _ => true)
    have h0 (z : Label L) : yes (clear (Function.extend e w z) s) = yes (clear z s) := by
      have hm (j : Fin L) (hj : j ∈ s) : Function.extend e w z j = z j := by
        apply Function.extend_apply'
        rintro ⟨_,rfl⟩
        exact hi hj
      apply congrArg yes
      exact propext (forall_congr' fun j => forall_congr' fun hj => by simp only [bad,hm j hj])
    have ht := thermal_insert hμ hβ e w (fun z => yes (clear z s)) (fun _ => yes_nn _) h0
    rw [Fintype.card_unit] at ht
    have hs (z : Label L) : yes (clear z (insert i s)) + yes (clear z s) * yes (z ∘ e = w) ≤
        yes (clear z s) := by
      by_cases hh : z ∘ e = w
      · have hm : bad z i = true := congrArg Prod.fst (congrFun hh ())
        have hn : ¬clear z (insert i s) := fun he => by
          have hf := he i (Finset.mem_insert_self _ _)
          simp [hm] at hf
        simp [hn,hh]
      · rw [yes_neg hh,mul_zero,add_zero]
        exact yes_mono fun h j hj => h j (Finset.mem_insert_of_mem hj)
    have he := (distM μ β L).mono hs
    rw [Law.add] at he
    rw [Finset.card_insert_of_notMem hi,pow_succ',decayM]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (decay_nonneg hβ))
    linarith

end Thermal
