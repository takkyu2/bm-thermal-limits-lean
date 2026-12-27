module

public import Thermal.Cosh

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

open ProbabilityTheory
def mirror (ν : Spectrum) := (ν:Measure ℝ) + (ν:Measure ℝ).map (fun x => -x)
instance (ν : Spectrum) : IsFiniteMeasure (mirror ν) := by unfold mirror; infer_instance

variable {ν ρ : Spectrum} {t : ℝ}
lemma mirror_exp (h : Capped ν) (ht : |t| ≤ stripRad) :
    Integrable (fun x : ℝ => Real.exp (t*x)) (mirror ν) := by
  rw [mirror,integrable_add_measure,integrable_map_measure (by fun_prop) (by fun_prop)]
  refine ⟨h.exp ht,?_⟩
  simpa [Function.comp_def] using h.exp (t := -t) (by rwa [abs_neg])

lemma mirror_mgf (h : Capped ν) (ht : |t| ≤ stripRad) :
    mgf id (mirror ν) t = 2 * ∫ x, Real.cosh (t*x) ∂(ν:Measure ℝ) := by
  have he := integrable_add_measure.mp (mirror_exp h ht)
  have ha := h.exp (t := -t) (by rwa [abs_neg])
  simp only [mgf,id_eq]
  rw [mirror,integral_add_measure he.1 he.2,integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_neg]
  simp only [neg_mul] at ha
  rw [← integral_add (h.exp ht) ha,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Real.cosh_eq]; ring)

def stripSet : Set ℂ := {z | |z.re| < stripRad}

lemma strip_zero : (0:ℂ) ∈ stripSet := by simpa [stripSet] using stripRad_pos
lemma strip_connected : IsPreconnected stripSet := by
  suffices Convex ℝ stripSet from this.isPreconnected
  intro x hx y hy a b ha hb hab
  change |(a • x + b • y).re| < stripRad
  simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,abs_lt]
  change |x.re| < stripRad at hx
  change |y.re| < stripRad at hy
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_lt.mp hy
  change -stripRad < a*x.re+b*y.re ∧ a*x.re+b*y.re < stripRad
  by_cases h : a = 0
  · simp [h,show b = 1 by linarith,hy₁,hy₂]
  constructor <;> nlinarith [mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (sub_pos.mpr hx₁),
    mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (sub_pos.mpr hx₂),
    mul_nonneg hb (sub_pos.mpr hy₁).le,mul_nonneg hb (sub_pos.mpr hy₂).le]

lemma strip_analytic (h : Capped ν) : AnalyticOnNhd ℂ (complexMGF id (mirror ν)) stripSet := by
  apply analyticOnNhd_complexMGF.mono
  intro z hz
  change z.re ∈ interior _
  apply mem_interior.mpr
  refine ⟨{t : ℝ | |t| < stripRad},fun t ht => mirror_exp h (le_of_lt ht),?_,hz⟩
  exact isOpen_lt continuous_abs continuous_const

lemma mirror_eq (h : Capped ν) (g : Capped ρ) (he : ∀ k, evenMoment ν k = evenMoment ρ k) :
    mirror ν = mirror ρ := by
  have ht : ∀ t : ℝ, |t| ≤ stripRad →
      complexMGF id (mirror ν) t = complexMGF id (mirror ρ) t := by
    intro t ht
    rw [complexMGF_ofReal,complexMGF_ofReal,mirror_mgf h ht,mirror_mgf g ht]
    have hf := cosh_integrals h ht
    simp only [he] at hf
    rw [tendsto_nhds_unique hf (cosh_integrals g ht)]
  have hf : ∃ᶠ z : ℂ in 𝓝[≠] (0:ℂ), complexMGF id (mirror ν) z = complexMGF id (mirror ρ) z := by
    have h0 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] (0:ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · apply Tendsto.mono_left _ nhdsWithin_le_nhds
        simpa using Complex.continuous_ofReal.tendsto 0
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.mpr hx
    have hr : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < stripRad :=
      (continuous_abs.tendsto _).mono_left nhdsWithin_le_nhds |>.eventually
        (gt_mem_nhds (by simpa using stripRad_pos))
    intro hn
    obtain ⟨x,hx,hx'⟩ := (hr.and (h0.eventually hn)).exists
    exact hx' (ht x hx.le)
  have ha := (strip_analytic h).eqOn_of_preconnected_of_frequently_eq (strip_analytic g)
    strip_connected strip_zero hf
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I,← complexMGF_id_mul_I]
  exact ha (by simpa [stripSet] using stripRad_pos)

lemma mirror_fold (h : Capped ν) :
    (mirror ν).map (fun x => |x|) = (ν:Measure ℝ) + (ν:Measure ℝ) := by
  have hn : ∀ᵐ x ∂(ν:Measure ℝ), 0 ≤ x := by
    rw [ae_iff]
    simpa [not_le,Iio] using (mass_zero_iff ν _).mp h.pos
  have he : (ν:Measure ℝ).map (fun x => |x|) = (ν:Measure ℝ) :=
    (Measure.map_congr (g := id) (hn.mono fun _ hx => abs_of_nonneg hx)).trans Measure.map_id
  rw [mirror,Measure.map_add _ _ (by fun_prop),he,Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using congrArg ((ν:Measure ℝ) + ·) he

lemma Capped.unique (h : Capped ν) (g : Capped ρ) (he : ∀ k, evenMoment ν k = evenMoment ρ k) :
    ν = ρ := by
  have hh := mirror_fold h
  rw [mirror_eq h g he,mirror_fold g] at hh
  apply FiniteMeasure.toMeasure_injective
  ext s
  have hs := congrArg (fun m : Measure ℝ => m s) hh
  simp only [add_apply,← two_mul] at hs
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp hs.symm

end Thermal
