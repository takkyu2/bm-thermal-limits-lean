module

public import Thermal.Inverse
public import Thermal.Pieces

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {μ β : ℝ} {L l : ℕ}

lemma held_bound [NeZero L] (hμ : InWindow μ) (hb : 0 < β) (z : Label L) :
    (held μ z).opt β invTwo ≤ Real.pi * β * (L:ℝ)^2 ∧
      (held μ z).opt β 1 ≤ envelope β L :=
  finite_envelope hb (held_herm μ z) ((H_bound hμ z).trans (by linarith [(Nat.cast_nonneg (α := ℝ) L)]))
    (P_bound z)

lemma segH_norm (hμ : InWindow μ) (a b : Spin) (hl : 0 < l) : ‖segH μ a b l‖ ≤ 36 * l := by
  have hE : ‖energy (segV (l := l) μ a b)‖ ≤ ((l:ℝ)+1) * 16 := by
    apply energy_norm (by positivity)
    intro x
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum fun _ _ => bond_bound hμ _ _ _ _).trans_eq ?_
    simp
  have hp : (1:ℝ) ≤ l := by exact_mod_cast hl
  exact (norm_sub_le _ _).trans ((add_le_add hE (quantum_bound _)).trans (by linarith))

lemma segP_norm (l : ℕ) : ‖segP l‖ ≤ l := by
  apply energy_norm (by positivity)
  intro x
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [Pi.one_apply,one_mul]
  exact (Finset.sum_le_sum fun _ _ => right_bound _ _).trans_eq (by simp)

lemma fragment_bound (hμ : InWindow μ) (hb : 0 < β) (a b : Spin) (l : ℕ) :
    (fragment μ a b l).opt β invTwo ≤ Real.pi * β * (l:ℝ)^2 ∧
      (fragment μ a b l).opt β 1 ≤ envelope β l := by
  by_cases hl : 0 < l
  · exact finite_envelope hb (seg_herm _ _ _ _) (segH_norm hμ a b hl) (segP_norm l)
  · have he := Nat.eq_zero_of_not_pos hl
    subst l
    have hk : segP 0 = energy (fun _ => 0) := by
      unfold segP ringP
      apply congrArg energy
      funext x
      simp [scalarP]
    simp [fragment,hk,scalar_dark (seg_herm _ _ _ _),envelope]

abbrev Ends := Spin × Spin
def allEnds (μ β : ℝ) (l : ℕ) : Spectrum :=
  ∑ e : Ends, (fragment μ e.1 e.2 l).light β
def stageM (μ β : ℝ) (l : ℕ) : Spectrum :=
  ((decayM β)^l).toNNReal • allEnds μ β l

lemma stage_mass (μ : ℝ) (hb : 0 < β) (l : ℕ) (s : Set ℝ) :
    mass (stageM μ β l) s =
      (decayM β)^l * ∑ e : Ends, (fragment μ e.1 e.2 l).opt β (s.indicator 1) := by
  rw [stageM,mass_scale _ _ (pow_nonneg (decay_nonneg hb) _)]
  simp only [allEnds,mass_sum,Table.light_mass _ hb]

lemma stage_integrable (μ β : ℝ) (l : ℕ) (f : ℝ → ℝ) :
    Integrable f (stageM μ β l : Measure ℝ) := by
  rw [stageM,FiniteMeasure.toMeasure_smul]
  apply Integrable.smul_measure_nnreal
  rw [allEnds,FiniteMeasure.toMeasure_sum,integrable_finsetSum_measure]
  exact fun _ _ => Table.integrable _ _ _

lemma stage_integral (μ : ℝ) (hb : 0 < β) (l : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(stageM μ β l : Measure ℝ) =
      (decayM β)^l * ∑ e : Ends, (fragment μ e.1 e.2 l).opt β f := by
  rw [stageM,FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,allEnds,
    FiniteMeasure.toMeasure_sum,integral_finsetSum_measure (fun _ _ => Table.integrable _ _ _)]
  simp only [Table.integral _ hb,NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (decay_nonneg hb) _),
    smul_eq_mul]

lemma stage_sum (hβ : 0 < β) (μ : ℝ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (C : ℝ) (k : ℕ)
    (h : ∀ l a b, (fragment μ a b l).opt β f ≤ C * (l:ℝ)^k) :
    Summable fun l => ∫ x, f x ∂(stageM μ β l : Measure ℝ) := by
  have hd := summable_pow_mul_geometric_of_norm_lt_one k (r := decayM β)
    (by rw [Real.norm_eq_abs,abs_of_nonneg (decay_nonneg hβ)]; exact decay_lt _)
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg hf) ?_
    (hd.mul_left ((Fintype.card Ends:ℝ)*C))
  intro l
  rw [stage_integral _ hβ]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun e _ => h l e.1 e.2))
    (pow_nonneg (decay_nonneg hβ) l)).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

def capM (μ β : ℝ) := Measure.sum fun l : ℕ => (stageM μ β l : Measure ℝ)

lemma cap_test (hb : 0 < β) (μ : ℝ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (C : ℝ) (k : ℕ) (h : ∀ l a b, (fragment μ a b l).opt β f ≤ C * (l:ℝ)^k) :
    Integrable f (capM μ β) := by
  refine integrable_sum_measure (fun l => stage_integrable _ _ _ _) ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (hf _)]
  exact stage_sum hb μ f hf C k h

lemma cap_finite (hμ : InWindow μ) (hb : 0 < β) : IsFiniteMeasure (capM μ β) := by
  have h := cap_test hb μ 1 (fun _ => zero_le_one) (72^2 * Real.pi * β) 4
    (fun l a b => (fragment_bound hμ hb a b l).2)
  exact (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).mp h

lemma cap_inverse (hμ : InWindow μ) (hb : 0 < β) : Integrable invTwo (capM μ β) :=
  cap_test hb μ invTwo invTwo_nn (Real.pi * β) 2
    (fun l a b => (fragment_bound hμ hb a b l).1)

lemma cap_partial (hμ : InWindow μ) (hb : 0 < β) (s : Set ℝ) (n : ℕ) :
    (∑ l ∈ Finset.range n, mass (stageM μ β l) s) ≤ (capM μ β).real s := by
  have := cap_finite hμ hb
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (capM μ β).real s)).mp
  rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _),capM,
    Measure.sum_apply_of_countable,ENNReal.ofReal_sum_of_nonneg (fun _ _ => mass_nn _ _)]
  simp only [coe_mass]
  exact sum_le_tsum _

end Thermal
