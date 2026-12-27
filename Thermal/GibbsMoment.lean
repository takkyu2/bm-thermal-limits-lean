module

public import Thermal.NestGap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

set_option synthInstance.maxSize 20000

def evenMoment (ν : Spectrum) (k : ℕ) := ∫ x, x^(2*k) ∂(ν:Measure ℝ)
def momentCap (k : ℕ) := Real.pi / 8 * scaleN (2*k+2)

variable {μ β : ℝ} {L : ℕ} [NeZero L]

lemma optical_integrable (μ β : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    Integrable f (opticalM μ β n : Measure ℝ) := by
  unfold opticalM
  dsimp only
  rw [FiniteMeasure.toMeasure_smul]
  exact Integrable.smul_measure_nnreal (Table.integrable _ _ _)

lemma optical_integral (μ : ℝ) (hb : 0 < β) (n : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(opticalM μ β n : Measure ℝ) =
      (rowM μ (n+3)).opt β f / ((n+3:ℕ):ℝ) := by
  unfold opticalM
  dsimp only
  rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,Table.integral _ hb,torus_per_row]
  rw [NNReal.smul_def,Real.coe_toNNReal _ (by positivity),smul_eq_mul]
  field_simp

lemma physical_nest (μ : ℝ) (a : Cuts L) (k : ℕ) (ρ : Ensemble (Row L)) :
    ρ.obs (comm (ringP a) (nest (ringH μ a) (2*k+1) (ringP a))) =
      1/4 * ρ.obs (opticalMoment μ a false (2*k+1)) := by
  rw [spin_erg,normal_nest,show (1/2:ℂ)*(1/2) = ((1/4:ℝ):ℂ) by norm_num,
    ρ.real_mul,opticalMoment,periodic_ham]

lemma hotMoment_rule (μ β : ℝ) (k : ℕ) :
    (rowM μ L).opt β (fun x => x^(2*k)) / L =
      Real.pi / 8 * hotMom μ β (2*k+1) L := by
  rw [hotMom,traceM,boltz_ratio,Table.opt,response,rowM,Table.mix_raw]
  rw [Fintype.sum_prod_type_right]
  simp only [raw_modes (ringH_herm μ _) (ringP_herm _),physical_nest,column,eigenM]
  change ((∑ a : Cuts L, Real.pi / 2 * ∑ j,
    Real.exp (-β*(table (ringH μ a) (ringP a)).E j) *
      (1/4*(eigenM μ (j,a)).obs (opticalMoment μ a false (2*k+1)))) /
       Z β (rowM μ L).E) / L = _
  simp only [← mul_div_assoc,← Finset.sum_div]
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [rowM,Table.mix,eigenM]
  ring

lemma thermal_mom (μ : ℝ) (hb : 0 < β) (k n : ℕ) :
    evenMoment (opticalM μ β n) k = Real.pi / 8 * hotMom μ β (2*k+1) (n+3) := by
  rw [evenMoment,optical_integral μ hb,hotMoment_rule]

lemma thermal_momentCap (hμ : InWindow μ) (hb : 0 < β) (k n : ℕ) :
    evenMoment (opticalM μ β n) k ≤ momentCap k := by
  rw [thermal_mom _ hb,momentCap]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Law.bound _ fun _ => (le_abs_self _).trans (column_bound hμ _ _ _ _)

lemma joint_mom {α : Type} {l : Filter α} {f : α → ℝ} {g : α → ℕ}
    (hμ : InWindow μ) (hf : Tendsto f l atTop) (hg : Tendsto g l atTop)
    {k : ℕ} {v : ℝ} (hv : Tendsto (Scene.sample μ (2*k+1)) Scene.cold (𝓝 v)) :
    Tendsto (fun i => evenMoment (opticalM μ (f i) (g i)) k) l (𝓝 (Real.pi/8 * v)) := by
  have hm : Tendsto (fun i => g i+3) l atTop := tendsto_atTop_mono (fun i => by omega) hg
  apply ((thermal_sample hμ hm hf hv).const_mul (Real.pi/8)).congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i h
  exact (thermal_mom _ h _ _).symm

end Thermal
