module

public import Thermal.OptLocal

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {μ : ℝ} {L : ℕ} [NeZero L]

def bill (a : Cuts L) (ρ : Ensemble (Row L)) :=
  1 + defects a + ∑ c, 2 * countQ (strand L c) ρ
def align (a : Cuts L) (ρ : Ensemble (Row L)) (t : Bool) (i : Fin L) : Scene :=
  ⟨L,inferInstance,i,a,ρ,t⟩

lemma sum_load (a : Cuts L) (ρ : Ensemble (Row L)) (t : Bool) (r : ℕ) :
    ∑ i, (align a ρ t i).load r = (radius r).card * bill a ρ := by
  simp only [Scene.load,align,Scene.loc]
  rw [Finset.sum_comm]
  simp only [sum_shift (chargeAt a ρ),chargeAt_sum,Finset.sum_const,nsmul_eq_mul,bill]

lemma sum_sample (μ : ℝ) (n : ℕ) (a : Cuts L) (ρ : Ensemble (Row L)) (t : Bool) :
    ∑ i, Scene.sample μ n (align a ρ t i) = ρ.obs (opticalMoment μ a t n) := by
  rw [local_sum,map_sum]
  rfl

def column (μ : ℝ) (n : ℕ) (a : Cuts L) (ρ : Ensemble (Row L)) (t : Bool) :=
  ρ.obs (opticalMoment μ a t n) / L

lemma column_bound (hμ : InWindow μ) (n : ℕ) (a : Cuts L) (ρ : Ensemble (Row L))
    (t : Bool) : |column μ n a ρ t| ≤ scaleN (n+1) := by
  rw [column,abs_div,abs_of_pos (Lpos L),div_le_iff₀ (Lpos L),← sum_sample]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => scaleN (n+1)) ?_).trans
  · simp [mul_comm]
  exact fun i _ => (ρ.obs_bound _).trans (local_bound_n hμ _ _ _ _)

lemma column_limit (hμ : InWindow μ) (n : ℕ) {v : ℝ}
    (hv : Tendsto (Scene.sample μ n) Scene.cold (𝓝 v)) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (a : Cuts L) (ρ : Ensemble (Row L)) (t : Bool),
      |column μ n a ρ t - v| ≤ ε + C * (bill a ρ / L) := by
  obtain ⟨r,δ,hδ,h⟩ := Metric.tendsto_nhds.mp hv ε he
  let K := (scaleN (n+1) + |v|) / δ
  have hK : 0 ≤ K := div_nonneg (add_nonneg (scaleN_nn _) (abs_nonneg _)) hδ.le
  have hh (s : Scene) : |Scene.sample μ n s - v| ≤ ε + K * s.load r := by
    by_cases hs : s.load r < δ
    · have hx : dist (Scene.sample μ n s) v < ε := h s hs
      rw [Real.dist_eq] at hx
      exact hx.le.trans (le_add_of_nonneg_right (mul_nonneg hK (s.load_nn _)))
    · have hx : |Scene.sample μ n s| ≤ scaleN (n+1) :=
        (s.state.obs_bound _).trans (local_bound_n hμ _ _ _ _)
      have hy := mul_le_mul_of_nonneg_left (not_lt.mp hs) hK
      rw [show K*δ = _ from div_mul_cancel₀ _ hδ.ne'] at hy
      linarith [abs_sub (Scene.sample μ n s) v]
  refine ⟨K*(radius r).card,by positivity,?_⟩
  intro L _ a ρ t
  have hs := (Finset.abs_sum_le_sum_abs (fun i : Fin L => Scene.sample μ n (align a ρ t i) - v)
    Finset.univ).trans (Finset.sum_le_sum (fun i _ => hh _))
  rw [Finset.sum_sub_distrib,sum_sample,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin,Finset.sum_add_distrib,← Finset.mul_sum,sum_load,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hs
  have sub (x : ℝ) : x / L - v = (x - L * v) / L := by
    rw [sub_div,mul_div_cancel_left₀ _ (Lpos L).ne']
  rw [column,sub,abs_div,abs_of_pos (Lpos L),div_le_iff₀ (Lpos L)]
  rw [add_mul,mul_assoc (_ * _ : ℝ),div_mul_cancel₀ _ (Lpos L).ne']
  simpa only [mul_comm ε _,mul_assoc] using hs

end Thermal
