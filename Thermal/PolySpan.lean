module

public import Thermal.PowerLimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

lemma continuous_int {f : X → ℝ} (h : Continuous f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := h.integrable_of_hasCompactSupport (.of_compactSpace _)

def meanFun (μ : ProbabilityMeasure X) : C(X,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂(μ:Measure X)
      map_add' := fun f g => integral_add (continuous_int f.continuous _) (continuous_int g.continuous _)
      map_smul' := fun r f => integral_const_mul r _ }
    1 (fun f => by
      rw [one_mul]
      simpa using norm_integral_le_of_norm_le_const (μ:=(μ:Measure X)) (f:=fun x => f x)
        (Eventually.of_forall (fun x => f.norm_coe_le_norm x)))

lemma meanFun_eq (μ : ProbabilityMeasure X) (f : C(X,ℝ)) :
    meanFun μ f = ∫ x, f x ∂(μ:Measure X) := rfl

lemma mean_bound (μ : ProbabilityMeasure X) (f : C(X,ℝ)) :
    ‖meanFun μ f‖ ≤ ‖f‖ := by
  simpa [meanFun_eq] using norm_integral_le_of_norm_le_const (μ:=(μ:Measure X))
    (f:=fun x => f x) (Eventually.of_forall (fun x => f.norm_coe_le_norm x))

lemma cont_mean (f : C(X,ℝ)) : Continuous (fun μ : ProbabilityMeasure X => meanFun μ f) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction (BoundedContinuousFunction.mkOfCompact f)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma poly_span (T : Set C(X,ℝ)) (ho : 1 ∈ T) (hm : ∀ x ∈ T, ∀ y ∈ T, x*y ∈ T)
    (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, f x ≠ f y) :
    closure (Submodule.span ℝ T : Set C(X,ℝ)) = univ := by
  let V := Submodule.span ℝ T
  have hmul (x y : C(X,ℝ)) (hx : x ∈ V) (hy : y ∈ V) : x*y ∈ V := by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy => exact Submodule.subset_span (hm x hx y hy)
    | zero_left | zero_right => simp
    | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact V.add_mem h k
    | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact V.add_mem h k
    | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact V.smul_mem r h
    | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact V.smul_mem r h
  let A := V.toSubalgebra (Submodule.subset_span ho) hmul
  have hA : A.SeparatesPoints := by
    intro x y he
    obtain ⟨f,hf,hv⟩ := hs x y he
    exact ⟨f,⟨f,show f ∈ V from Submodule.subset_span hf,rfl⟩,hv⟩
  have he := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA
  exact congrArg (fun a : Subalgebra ℝ C(X,ℝ) => (a:Set C(X,ℝ))) he

lemma determine_prob [T2Space (ProbabilityMeasure X)]
    (T : Set C(X,ℝ)) (ho : 1 ∈ T) (hm : ∀ x ∈ T, ∀ y ∈ T, x*y ∈ T)
    (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, f x ≠ f y)
    {μ ν : ProbabilityMeasure X} (ht : ∀ f ∈ T, meanFun μ f = meanFun ν f) : μ = ν := by
  have he : (Submodule.span ℝ T : Set C(X,ℝ)) ⊆ {f | meanFun μ f = meanFun ν f} := by
    intro f hf
    change meanFun μ f = meanFun ν f
    induction hf using Submodule.span_induction with
    | mem f h => exact ht f h
    | zero => simp
    | add f g _ _ hf hg => rw [map_add,map_add,hf,hg]
    | smul a f _ h => rw [map_smul,map_smul,h]
  have hh := closure_minimal he (isClosed_eq (meanFun μ).continuous (meanFun ν).continuous)
  rw [poly_span T ho hm hs] at hh
  have h : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hv : meanFun μ f.toContinuousMap = meanFun ν f.toContinuousMap := hh (mem_univ _)
    change Tendsto (fun _ => meanFun μ f.toContinuousMap) atTop (𝓝 (meanFun ν f.toContinuousMap))
    rw [hv]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds h

end Thermal
