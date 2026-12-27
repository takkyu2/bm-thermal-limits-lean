module

public import Thermal.Clip

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def ccoef (t : ℝ) (k : ℕ) := t^(2*k) / ((2*k).factorial:ℝ)
def stripRad : ℝ := 1/640
lemma stripRad_pos : 0 < stripRad := by norm_num [stripRad]
lemma coef_nn (t : ℝ) (k : ℕ) : 0 ≤ ccoef t k :=
  div_nonneg (even_nn k t) (by positivity)

lemma pow_small (k : ℕ) : (k:ℝ) + 1 ≤ 2^k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith

lemma series_bound {t : ℝ} (ht : |t| ≤ stripRad) (k : ℕ) :
    ccoef t k * momentCap k ≤ (Real.pi / 8 * 160^2 * 4) * (1/4:ℝ)^k := by
  have ha : 0 ≤ 160^2 * t^2 := by positivity
  have hb : 160^2*t^2 ≤ 1/16 := by
    rw [← sq_abs t]
    unfold stripRad at ht
    nlinarith [abs_nonneg t]
  have h1 : ((2*k:ℕ):ℝ)+1 ≤ 2*2^k := by push_cast; linarith [pow_small k]
  have h2 : ((2*k:ℕ):ℝ)+2 ≤ 2*2^k := by push_cast; linarith [pow_small k]

  calc
    _ = Real.pi / 8 * 160^2 * (160^2*t^2)^k * ((((2*k:ℕ):ℝ)+2) * (((2*k:ℕ):ℝ)+1)) := by
      unfold ccoef momentCap scaleN
      rw [Nat.factorial_succ,Nat.factorial_succ,pow_add,pow_mul,pow_mul]
      simp only [Nat.cast_mul,Nat.cast_succ,mul_pow]
      have hh : ((2*k).factorial:ℝ) ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ Real.pi / 8 * 160^2 * (1/16:ℝ)^k * ((2*2^k)*(2*2^k)) := by gcongr
    _ = _ := by
      rw [show (1/4:ℝ) = (1/16)*2*2 by norm_num, mul_pow, mul_pow]
      ring

def coshPart (t : ℝ) (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, ccoef t k * x^(2*k)

lemma cosh_tendsto (t x : ℝ) :
    Tendsto (fun n => coshPart t n x) atTop (𝓝 (Real.cosh (t*x))) := by
  refine (Real.hasSum_cosh (t*x)).tendsto_sum_nat.congr' (Eventually.of_forall fun n => ?_)
  exact Finset.sum_congr rfl fun k _ => by rw [mul_pow,ccoef]; ring

variable {ν : Spectrum} {t : ℝ}
lemma cosh_int_piece (h : Capped ν) (t : ℝ) (n : ℕ) :
    Integrable (coshPart t n) (ν:Measure ℝ) :=
  integrable_finsetSum _ fun k _ => (h.finite k).const_mul _

lemma cosh_piece (h : Capped ν) (t : ℝ) (n : ℕ) :
    ∫ x, coshPart t n x ∂(ν:Measure ℝ) = ∑ k ∈ Finset.range n, ccoef t k * evenMoment ν k := by
  unfold coshPart
  rw [integral_finsetSum _ (fun k _ => (h.finite k).const_mul _)]
  simp only [evenMoment,integral_const_mul]

lemma cosh_mono (t x : ℝ) : Monotone fun n => coshPart t n x :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => mul_nonneg (coef_nn _ _) (even_nn _ _))

lemma Capped.cosh (h : Capped ν) (ht : |t| ≤ stripRad) :
    Integrable (fun x : ℝ => Real.cosh (t*x)) (ν:Measure ℝ) := by
  let C := Real.pi / 8 * 160^2 * 4
  have hg : Summable (fun k : ℕ => C * (1/4:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/4:ℝ) < 1)).mul_left C
  apply integrable_by_increase (C := ∑' k : ℕ, C * (1/4:ℝ)^k) (by fun_prop)
    (fun _ => (Real.cosh_pos _).le) _ (cosh_int_piece h t) (cosh_tendsto t) _ (cosh_mono t)
  · exact fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (coef_nn _ _) (even_nn _ _)
  · intro n
    rw [cosh_piece h]
    apply le_trans _ (hg.sum_le_tsum (Finset.range n) fun _ _ => by unfold C; positivity)
    exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (h.bound k)
      (coef_nn _ _)).trans (series_bound ht k)

lemma Capped.exp (h : Capped ν) (ht : |t| ≤ stripRad) :
    Integrable (fun x : ℝ => Real.exp (t*x)) (ν:Measure ℝ) := by
  apply ((h.cosh ht).const_mul 2).mono' (by fun_prop)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.cosh_eq]
  linarith [Real.exp_pos (-(t*x))]

lemma cosh_integrals (h : Capped ν) (ht : |t| ≤ stripRad) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, ccoef t k * evenMoment ν k) atTop
      (𝓝 (∫ x, Real.cosh (t*x) ∂(ν:Measure ℝ))) := by
  have he := integral_tendsto_of_tendsto_of_monotone (cosh_int_piece h t) (h.cosh ht)
    (Eventually.of_forall (cosh_mono t)) (Eventually.of_forall (cosh_tendsto t))
  simpa only [cosh_piece h] using he

end Thermal
