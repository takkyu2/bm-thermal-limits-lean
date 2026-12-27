module

public import Thermal.Ramp

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma integral_of_real_density {g : ℝ → ℝ} (hg : Continuous g) (hp : ∀ x, 0 < g x)
    (μ : Measure ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (g x))) = ∫ x, f x*g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (hp x).le,mul_comm])

lemma LowTests.density {ν : Spectrum} {g : ℝ → ℝ} (h : LowTests ν g) (hg : Continuous g)
    (hp : ∀ x, 0 < g x) : LowDensity ν g := by
  have hi : IntegrableOn g (Ioo (0:ℝ) 1) volume :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  let μ := (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun x => ENNReal.ofReal (g x))
  have hm : IsFiniteMeasure μ := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hp x).le)]
    exact ENNReal.ofReal_ne_top)
  have hs : μ.restrict (Iio 1) = μ := by
    unfold μ
    rw [restrict_withDensity measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      inter_eq_right.mpr Ioo_subset_Iio_self]
  refine ⟨hg,hp,Eq.trans (open_test_ext ?_) hs⟩
  intro f h₀ h₁
  unfold μ
  rw [integral_of_real_density hg hp,h f h₀ h₁,Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma vacuum_density {A : ℝ} {ν : Spectrum} (hν : Tendsto vacuumSeries atTop (𝓝 ν))
    (ha : 0 < A) (hA : Tendsto flatAmplitude atTop (𝓝 A)) :
    ∃ g, LowDensity ν g ∧ g 0 = coefficient A := by
  obtain ⟨m,hm⟩ := pair_weak
  exact ⟨lowDensity A m,(density_test hν hA hm).density (density_cont _ _) (density_pos ha m),
    density_zero_eq _ _⟩

variable {ν : Spectrum} {g : ℝ → ℝ}

lemma LowDensity.int (h : LowDensity ν g) {s : Set ℝ} (hs : MeasurableSet s)
    (h₁ : s ⊆ Ioo 0 1) (f : ℝ → ℝ) :
    (∫ x in s, f x ∂(ν:Measure ℝ)) = ∫ x in s, f x*g x := by
  rw [← Measure.restrict_restrict_of_subset (h₁.trans Ioo_subset_Iio_self),h.2.2,
    restrict_withDensity hs,Measure.restrict_restrict_of_subset h₁,
    integral_of_real_density h.1 h.2.1]

lemma LowDensity.mass_eq (h : LowDensity ν g) {s : Set ℝ} (hs : MeasurableSet s)
    (h₁ : s ⊆ Ioo 0 1) : mass ν s = ∫ x in s, g x := by
  simpa [setIntegral_const,mass_real] using h.int hs h₁ (fun _ => 1)

lemma LowDensity.no_atom (h : LowDensity ν g) {x : ℝ} (hx : x < 1) :
    mass ν {x} = 0 := by
  have hs : ({x}:Set ℝ) ⊆ Iio 1 := singleton_subset_iff.mpr hx
  rw [mass_zero_iff,← inter_eq_left.mpr hs,← Measure.restrict_apply (measurableSet_singleton _),h.2.2]
  exact (withDensity_absolutelyContinuous _ _) (measure_singleton x)

end Thermal
