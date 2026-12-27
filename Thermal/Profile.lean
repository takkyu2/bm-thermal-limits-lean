module

public import Thermal.Stairs

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {f : ℝ → ℝ} {A : ℝ} {m : ProbabilityMeasure ShapePair}

lemma positive_stairs (h : ∀ x, 0 ≤ f x) (j : ℕ) (s : ℝ)
    (hs : s ∈ Ioc (0:ℝ) (1/8)) : 0 ≤ stairs j f s := by
  rw [stairs,block,Finset.mul_sum]
  refine Finset.sum_nonneg fun p hp => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nonneg fun q hq => ?_
  rw [term_exact f hp hq (step_bounds j hs).2]
  exact mul_nonneg (term_base h _ _ _) (Real.exp_pos _).le

lemma stairs_limit (hA : Tendsto flatAmplitude atTop (𝓝 A))
    (hm : Tendsto pairLaw atTop (𝓝 m)) (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x) :
    Tendsto (fun j => ∫ s in Ioc (0:ℝ) (1/8), stairs j f s) atTop
      (𝓝 (∫ s in Ioc (0:ℝ) (1/8), ∫ z, profile A f s z ∂(m:Measure ShapePair))) := by
  obtain ⟨C,hC⟩ := block_compare hf h₀
  obtain ⟨B,hB⟩ := approx_bound hf C hA hm
  have he {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) (j : ℕ) :=
    hC (stride j) (stepLevel j s) (step_bounds j hs).1 (step_bounds j hs).2
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun j => (stairs_meas j f).aestronglyMeasurable)
    (integrableOn_const measure_Ioc_lt_top.ne)
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (positive_stairs h₀ j s hs)]
    exact (he hs j).2.trans ((le_abs_self _).trans (hB _ (step_scale j hs) _ _))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have ha (c : ℝ) := approx_limit hf c hA hm stride_top (step_top hs.1) (step_limit hs.1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (ha (-C)) (ha C)
    (fun j => (he hs j).1) (fun j => (he hs j).2)

lemma first_vanish (hA : Tendsto flatAmplitude atTop (𝓝 A)) (hf : Continuous f) :
    Tendsto (fun j => block (stride j) f 0) atTop (𝓝 0) := by
  have ht := (((base_limit hA).const_mul (Real.pi/4)).mul gap_limit).mul
    ((hf.tendsto _).comp gap_limit)
  rw [mul_zero,zero_mul] at ht
  exact (ht.comp stride_top).congr' (Eventually.of_forall fun j => (block_zero _ _).symm)

lemma profile_test {ν : Spectrum} (hν : Tendsto vacuumSeries atTop (𝓝 ν))
    (hA : Tendsto flatAmplitude atTop (𝓝 A)) (hm : Tendsto pairLaw atTop (𝓝 m))
    (f : BoundedContinuousFunction ℝ ℝ) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, 1 ≤ x → f x = 0) :
    (∫ x, f x ∂(ν:Measure ℝ)) =
      ∫ s in Ioc (0:ℝ) (1/8), ∫ z, profile A f s z ∂(m:Measure ShapePair) := by
  have ht : Tendsto (fun j => stride j - 3) atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro j; change j ≤ 8*(j+1) - 3; omega
  have hV := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν f).comp ht
  have hT := (stairs_limit hA hm f.continuous h₀).add (first_vanish hA f.continuous)
  rw [add_zero] at hT
  apply tendsto_nhds_unique hV
  apply hT.congr'
  refine Eventually.of_forall fun j => ?_
  change (∫ s in Ioc (0:ℝ) (1/8), stairs j f s) + block (stride j) f 0 =
    ∫ x, f x ∂(vacuumSeries (stride j - 3):Measure ℝ)
  have hv : vacuumSeries (stride j - 3) = vacLight (stride j) := by
    unfold vacuumSeries
    congr 1
  rw [hv,paired_integral (L:=stride j) (M:=j+1) rfl h₁,
    Finset.sum_range_succ',stairs_int]
  rfl

end Thermal
