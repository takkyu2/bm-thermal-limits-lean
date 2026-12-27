module

public import Thermal.Pattern
public import Thermal.Islands

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {μ β : ℝ}

def transition {ι : Type} [Fintype ι] [DecidableEq ι] (A : Table ι) : Set ℝ :=
  {x | ∃ i j, A.E j < A.E i ∧ A.current i j ≠ 0 ∧ A.E i - A.E j = x}

def lights (μ : ℝ) : Set ℝ :=
  {x | ∃ (l : ℕ) (a b : Spin), 0 < l ∧ x ∈ transition (fragment μ a b l)}

lemma lights_countable (μ : ℝ) : (lights μ).Countable := by
  let r (l : ℕ) (a b : Spin) (p : Row l × Row l) :=
    let F := fragment μ a b l
    F.E p.1 - F.E p.2
  refine (countable_iUnion (fun l => countable_iUnion (fun a =>
    countable_iUnion (fun b => countable_range (r l a b))))).mono ?_
  rintro x ⟨l,a,b,_,i,j,_,_,rfl⟩
  exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,⟨(i,j),rfl⟩⟩⟩⟩

lemma lights_pos (μ : ℝ) : lights μ ⊆ Ioi 0 := by
  rintro x ⟨l,a,b,_,i,j,h,_,rfl⟩
  exact sub_pos.mpr h

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma transition_pos (A : Table ι) (hb : 0 < β) {x : ℝ} (hx : x ∈ transition A) :
    0 < A.opt β (({x} : Set ℝ).indicator 1) := by
  obtain ⟨i,j,hij,hj,rfl⟩ := hx
  have hw := raw_witness A.E A.current hb i j
  have hd := sub_pos.mpr <| Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hij (neg_lt_zero.mpr hb))
  have he : 0 < coeff β 1 (A.E j) (A.E i) := by
    rw [coeff,ite_eq_left hij,Pi.one_apply,mul_one]
    exact div_pos (mul_pos Real.pi_pos hd) (sub_pos.mpr hij)
  exact div_pos ((mul_pos he (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj))).trans_le hw) (Z_pos _ _)

omit [Nonempty ι] in
lemma transition_zero (A : Table ι) {s : Set ℝ}
    (hs : ∀ x ∈ s, x ∉ transition A) : A.opt β (s.indicator 1) = 0 := by
  unfold Table.opt response
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases he : A.E j < A.E i
  · by_cases hx : A.E i - A.E j ∈ s
    · have hj : A.current i j = 0 :=
        by_contra fun h => hs _ hx ⟨i,j,he,h,rfl⟩
      simp [hj]
    · simp [coeff,hx]
  · simp [coeff,he]

lemma light_mass_pos (hμ : InWindow μ) (hb : 0 < β) {ν : Spectrum}
    (hv : Bulk (opticalM μ β) ν) {x : ℝ} (hx : x ∈ lights μ) : 0 < mass ν {x} := by
  obtain ⟨l,a,b,hl,hx⟩ := hx
  exact (mul_pos (chance_pos _ _) (transition_pos _ hb hx)).trans_le
    (fragment_lower hμ hb hv hl a b isClosed_singleton)

lemma cap_supported (hμ : InWindow μ) (hb : 0 < β) : capM μ β (lights μ)ᶜ = 0 := by
  have he (l : ℕ) (a b : Spin) :
      (fragment μ a b l).opt β ((lights μ)ᶜ.indicator 1) = 0 := by
    by_cases hl : 0 < l
    · refine transition_zero _ fun x hx h => ?_
      exact hx ⟨l,a,b,hl,h⟩
    · have h0 := Nat.eq_zero_of_not_pos hl
      subst l
      apply le_antisymm _ (Table.ind_nn _ hb _)
      rw [← Table.light_mass _ hb]
      apply (mass_mono _ (subset_univ _)).trans
      rw [Table.light_mass _ hb,indicator_univ]
      simpa [envelope] using (fragment_bound hμ hb a b 0).2
  have hz (l : ℕ) : (stageM μ β l : Measure ℝ) (lights μ)ᶜ = 0 := by
    rw [← mass_zero_iff,stage_mass μ hb]
    simp only [he,Finset.sum_const_zero,mul_zero]
  rw [capM,Measure.sum_apply_of_countable]
  simp [hz]

lemma thermal_support (hμ : InWindow μ) (hb : 0 < β) {ν : Spectrum}
    (hv : Bulk (opticalM μ β) ν) :
    (ν : Measure ℝ) (lights μ)ᶜ = 0 ∧ ∀ x ∈ lights μ, 0 < mass ν {x} :=
  ⟨le_zero_iff.mp ((dominated_hot hμ hb hv _).trans (cap_supported hμ hb).le),
    fun _ hx => light_mass_pos hμ hb hv hx⟩

end Thermal
