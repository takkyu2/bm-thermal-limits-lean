module

public import Thermal.GibbsMoment
public import Thermal.Tight

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

open scoped NNReal ENNReal

structure Capped (ν : Spectrum) : Prop where
  pos : mass ν (Iio 0) = 0
  finite : ∀ k : ℕ, Integrable (fun x : ℝ => x^(2*k)) (ν:Measure ℝ)
  bound : ∀ k, evenMoment ν k ≤ momentCap k

variable {ν : Spectrum}

lemma cap_nonneg (k : ℕ) : 0 ≤ momentCap k :=
  mul_nonneg (by positivity) (scaleN_nn _)

lemma hot_cap {μ β : ℝ} (hμ : InWindow μ) (hb : 0 < β) (n : ℕ) :
    Capped (opticalM μ β n) where
  pos := by
    rw [per_row _ hb]
    simp only [Table.opt,response,raw]
    have he (a b : ℝ) : coeff β ((Iio 0).indicator 1) a b = 0 := by
      unfold coeff
      split
      · rename_i h
        rw [Set.indicator_of_notMem (not_lt.mpr (sub_nonneg.mpr h.le) : b-a ∉ Iio 0),mul_zero]
      · rfl
    simp [he]
  finite _ := optical_integrable ..
  bound k := thermal_momentCap hμ hb k _

lemma even_nn (k : ℕ) (x : ℝ) : 0 ≤ x^(2*k) := (even_two_mul k).pow_nonneg x

lemma zeroth (ν : Spectrum) : evenMoment ν 0 = mass ν univ := by
  simp [evenMoment,mass_real]

lemma Capped.tail (h : Capped ν) {R : ℝ} (hR : 0 < R) :
    mass ν (Icc (-R) R)ᶜ ≤ momentCap 1 / R^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hR),mass_real]
  apply le_trans _ (h.bound 1)
  rw [evenMoment,← smul_eq_mul,← setIntegral_const]
  rw [← integral_indicator measurableSet_Icc.compl]
  apply integral_mono ((integrable_const _).indicator measurableSet_Icc.compl) (h.finite 1)
  intro x
  simp only [Set.indicator,Set.mem_compl_iff,mem_Icc,mul_one]
  split
  · rename_i he
    rw [← abs_le] at he
    exact (pow_le_pow_left₀ hR.le (not_le.mp he).le 2).trans_eq (sq_abs x)
  · exact sq_nonneg _

lemma cap_compacts : ∃ K : Set Spectrum, IsCompact K ∧ ∀ ν : Spectrum, Capped ν → ν ∈ K := by
  let v (n : ℕ) := (n:ℝ)+1
  let u (n : ℕ) := (momentCap 1 / (v n)^2).toNNReal
  have hv (n : ℕ) : 0 < v n := by unfold v; positivity
  have hu : Tendsto u atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simp only [u,Real.coe_toNNReal _ (div_nonneg (cap_nonneg _) (sq_nonneg _)),NNReal.coe_zero]
    have ht : Tendsto v atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop (R := ℝ))
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)
  refine ⟨_,isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (K := fun k => Icc (-v k) (v k)) (momentCap 0).toNNReal hu
    (fun _ => isCompact_Icc) (.inl inferInstance),fun ν h => ⟨?_,?_⟩⟩
  · have h0 := h.bound 0
    rw [zeroth] at h0
    exact NNReal.coe_le_coe.mp (h0.trans (Real.le_coe_toNNReal _))
  · intro n
    exact NNReal.coe_le_coe.mp ((h.tail (hv n)).trans (Real.le_coe_toNNReal _))

lemma integrable_by_increase {μ : Measure ℝ} {F : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {C : ℝ}
    (hm : Measurable F) (hn : ∀ x, 0 ≤ F x) (hfn : ∀ n x, 0 ≤ f n x)
    (hfi : ∀ n, Integrable (f n) μ) (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hu : ∀ n, ∫ x, f n x ∂μ ≤ C) (h : ∀ x, Monotone fun n => f n x) : Integrable F μ := by
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr ?_⟩
  have he := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (f := fun n x => ENNReal.ofReal (f n x)) (F := fun x => ENNReal.ofReal (F x))
    (fun n => (hfi n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun x _ _ h' => ENNReal.ofReal_le_ofReal (h x h'))
    (Eventually.of_forall fun x => (ENNReal.continuous_ofReal.tendsto _).comp (ht x))
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  apply le_of_tendsto' he
  intro n
  rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (Eventually.of_forall (hfn n))]
  exact ENNReal.ofReal_le_ofReal (hu n)

end Thermal
