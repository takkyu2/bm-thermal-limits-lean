module

public import Thermal.RefMoment
public import Thermal.VacGap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]
def formWeight (S : QuadSet L) := Real.pi / (4 * L) * omegaR S * totalRate S
def vacLight (L : ℕ) [NeZero L] : Spectrum :=
  ∑ S : QuadSet L, spike (omegaR S) (formWeight S)

lemma totalRate_nn (S : QuadSet L) : 0 ≤ totalRate S := by
  rw [totalRate,tr_sq,Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma formWeight_nn (S : QuadSet L) : 0 ≤ formWeight S :=
  mul_nonneg (mul_nonneg (by positivity) (omegaR_pos _).le) (totalRate_nn _)

lemma vac_integrable (f : ℝ → ℝ) : Integrable f (vacLight L : Measure ℝ) := by
  rw [vacLight,FiniteMeasure.toMeasure_sum,integrable_finsetSum_measure]
  exact fun _ _ => spike_integrable _ _ _
lemma vac_integral (f : ℝ → ℝ) : ∫ x, f x ∂(vacLight L:Measure ℝ) =
    ∑ S : QuadSet L, formWeight S * f (omegaR S) := by
  rw [vacLight,FiniteMeasure.toMeasure_sum,integral_finsetSum_measure
    (fun _ _ => spike_integrable _ _ _)]
  exact Finset.sum_congr rfl fun S _ => spike_integral _ _ (formWeight_nn _)
lemma vac_moment (μ : ℝ) (k : ℕ) :
    evenMoment (vacLight L) k = Real.pi/8 * refMom μ (2*k+1) L (nsBit L) := by
  rw [evenMoment,vac_integral,even_rate,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [formWeight,pow_succ]
  ring

lemma vac_cap {μ : ℝ} (hμ : InWindow μ) : Capped (vacLight L) where
  pos := by
    rw [vacLight,mass_sum]
    apply Finset.sum_eq_zero
    intro S _
    rw [spike_val _ _ (formWeight_nn _),Set.indicator_of_notMem
      (show omegaR S ∉ Iio 0 from not_lt.mpr (omegaR_pos _).le),mul_zero]
  finite _ := vac_integrable _
  bound k := by
    rw [vac_moment μ,momentCap]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (column_bound hμ _ _ _ _))
      (by positivity)

def vacuumSeries (n : ℕ) : Spectrum := vacLight (n+3)

lemma spectral_cooling {μ : ℝ} (hμ : InWindow μ) :
    ∃ ν, Capped ν ∧ Tendsto (slab μ) atTop (𝓝 ν) ∧ Tendsto vacuumSeries atTop (𝓝 ν) := by
  obtain ⟨ν,hν,hx,hv⟩ := slab_cools hμ
  refine ⟨ν,hν,hx,determined (Eventually.of_forall fun _ => vac_cap hμ) hν ?_⟩
  intro k
  apply (hv k (fun n => nsBit (n+3))).congr'
  exact Eventually.of_forall fun n => (vac_moment μ k).symm

end Thermal
