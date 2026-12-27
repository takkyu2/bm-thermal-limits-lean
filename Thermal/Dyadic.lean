module

public import Thermal.Little

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

lemma contract_zero (f g : ℝ → ℝ) (hn : ∀ t, 0 < t → 0 ≤ f t)
    (hc : ∀ d, 0 < d → ∃ C, ∀ t, d ≤ t → f t ≤ C)
    (h : ∀ t, 0 < t → f t ≤ g t + 3/4 * f (2*t))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun ε hε => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using ha.trans_le (hn t ht)
  obtain ⟨d,hd,hg'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hg.eventually (gt_mem_nhds (by positivity : 0 < ε/8)))
  have hd' : 0 < d := hd
  have hsmall (t : ℝ) (ht : 0 < t) (ht' : t < d) : g t < ε/8 := hg' ⟨ht,ht'⟩
  obtain ⟨M,hM⟩ := hc d hd
  let C := max M ε
  have hC : ε ≤ C := le_max_right _ _
  have hu (n : ℕ) (t : ℝ) (ht : d*(1/2:ℝ)^n ≤ t) : f t ≤ C := by
    induction n generalizing t with
    | zero =>
      simp only [pow_zero,mul_one] at ht
      exact (hM t ht).trans (le_max_left _ _)
    | succ n ih =>
      have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
      rcases le_or_gt d t with hh|hh
      · exact (hM t hh).trans (le_max_left _ _)
      rw [pow_succ] at ht
      have hm := ih (2*t) (by linarith)
      linarith [h t hp,hsmall t hp hh]
  have hu' (t : ℝ) (ht : 0 < t) : f t ≤ C := by
    obtain ⟨n,hk⟩ := exists_pow_lt_of_lt_one (div_pos ht hd') (by norm_num : (1/2:ℝ) < 1)
    exact hu n t (by rw [mul_comm]; exact ((lt_div_iff₀ hd').mp hk).le)
  have hv (n : ℕ) (t : ℝ) (ht : 0 < t) (hh : t < d*(1/2:ℝ)^n) :
      f t ≤ ε/2 + (3/4:ℝ)^n*C := by
    induction n generalizing t with
    | zero => rw [pow_zero,one_mul]; linarith [hu' t ht]
    | succ n ih =>
      have hq : t < d := hh.trans_le <|
        mul_le_of_le_one_right hd'.le (pow_le_one₀ (by norm_num) (by norm_num))
      rw [pow_succ] at hh ⊢
      have hm := ih (2*t) (by positivity) (by linarith)
      linarith [h t ht,hsmall t ht hq]
  have hc' : 0 < C := hε.trans_le hC
  obtain ⟨n,hk⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hc') (by norm_num : (3/4:ℝ) < 1)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < d*(1/2:ℝ)^n)] with t ht
  exact (hv n t ht.1 ht.2).trans_lt (by linarith [(lt_div_iff₀ hc').mp hk])

def broad (ν : Spectrum) (x t : ℝ) :=
  ∫ y, poisson t (x-y) ∂(ν : Measure ℝ)

lemma broad_int (ν : Spectrum) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => poisson t (x-y)) (ν : Measure ℝ) := by
  have h : Continuous (fun y => poisson t (x-y)) := by
    unfold poisson
    fun_prop (disch := intros; positivity)
  exact .of_bound h.aestronglyMeasurable (1/(Real.pi*t))
    (ae_of_all _ fun y => by simpa [abs_of_nonneg (poisson_nn ht _)] using poisson_bound ht (x-y))

lemma dyadic_bound (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    poisson t (x-y) ≤
      (Metric.closedBall x (3*t)).indicator (fun _ => 1/(Real.pi*t)) y +
        3/4 * poisson (2*t) (x-y) := by
  by_cases hy : y ∈ Metric.closedBall x (3*t)
  · rw [indicator_of_mem hy]
    exact (poisson_bound ht _).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (poisson_nn (by positivity) _)))
  · rw [indicator_of_notMem hy,zero_add]
    have he : 3*t < |x-y| := by
      simpa only [Metric.mem_closedBall,dist_comm y x,Real.dist_eq,not_le] using hy
    have hp := pow_le_pow_left₀ (by positivity) he.le 2
    rw [sq_abs] at hp
    unfold poisson
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sub_nonneg.mpr hp)
    nlinarith [mul_pos Real.pi_pos (pow_pos ht 3)]

end Thermal
