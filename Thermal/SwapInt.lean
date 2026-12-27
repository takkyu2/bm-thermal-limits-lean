module

public import Thermal.Jacobian

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma finite_swap (m : ProbabilityMeasure ShapePair) (a : ℝ) {F : ℝ → ShapePair → ℝ}
    (hF : Continuous F.uncurry) :
    (∫ x in Ioc 0 a, ∫ z, F x z ∂(m:Measure ShapePair)) =
      ∫ z, ∫ x in Ioc 0 a, F x z ∂volume ∂(m:Measure ShapePair) := by
  apply integral_integral_swap
  rw [Measure.restrict_prod_eq_prod_univ]
  have hi : IntegrableOn F.uncurry (Icc 0 a ×ˢ univ)
      ((volume:Measure ℝ).prod (m:Measure ShapePair)) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)

def LowTests (ν : Spectrum) (g : ℝ → ℝ) : Prop :=
  ∀ f : BoundedContinuousFunction ℝ ℝ, (∀ x, 0 ≤ f x) → (∀ x, 1 ≤ x → f x = 0) →
    (∫ x, f x ∂(ν:Measure ℝ)) = ∫ x in Ioc (0:ℝ) 1, f x * g x

lemma density_test {A : ℝ} {m : ProbabilityMeasure ShapePair} {ν : Spectrum}
    (hν : Tendsto vacuumSeries atTop (𝓝 ν)) (hA : Tendsto flatAmplitude atTop (𝓝 A))
    (hm : Tendsto pairLaw atTop (𝓝 m)) : LowTests ν (lowDensity A m) := by
  intro f h₀ h₁
  have hc : Continuous (Function.uncurry (fun x z => f x * responseAt A x z)) :=
    (f.continuous.comp continuous_fst).mul (response_cont A)
  rw [profile_test hν hA hm f h₀ h₁,finite_swap m _ (profile_cont A f.continuous)]
  simp_rw [profile_change A f.continuous h₁]
  rw [← finite_swap m 1 hc]
  simp_rw [integral_const_mul,lowDensity]

end Thermal
