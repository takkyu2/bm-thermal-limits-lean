module

public import Thermal.Cap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

open scoped ENNReal NNReal

def cutPower (k : ℕ) (R : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (x^(2*k)) (R^(2*k)))
    (by fun_prop) (R^(2*k)) fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (even_nn k x) (even_nn k R))]
      exact min_le_right _ _

lemma cutPower_le (k : ℕ) (R x : ℝ) : cutPower k R x ≤ x^(2*k) := min_le_left _ _

lemma cutPower_lift (k : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    x^(2*k) ≤ cutPower k R x + x^(2*(k+1))/R^2 := by
  by_cases h : |x| ≤ R
  · have hx := pow_le_pow_left₀ (abs_nonneg _) h (2*k)
    rw [(even_two_mul k).pow_abs] at hx
    change _ ≤ min _ _ + _
    rw [min_eq_left hx]
    exact le_add_of_nonneg_right (div_nonneg (even_nn _ _) (sq_nonneg _))
  · apply le_add_of_nonneg_of_le (le_min (even_nn _ _) (even_nn _ _))
    rw [le_div_iff₀ (sq_pos_of_pos hR),Nat.mul_succ,pow_add]
    apply mul_le_mul_of_nonneg_left _ (even_nn _ _)
    exact (pow_le_pow_left₀ hR.le (not_le.mp h).le 2).trans_eq (sq_abs _)

variable {ν : Spectrum}
def readCap (k : ℕ) (R : ℝ) (ν : Spectrum) := ∫ x, cutPower k R x ∂(ν:Measure ℝ)

lemma readCap_le (h : Capped ν) (k : ℕ) (R : ℝ) :
    readCap k R ν ≤ evenMoment ν k :=
  integral_mono ((cutPower k R).integrable _) (h.finite _) (cutPower_le k R)

lemma readCap_error (h : Capped ν) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    evenMoment ν k ≤ readCap k R ν + momentCap (k+1) / R^2 := by
  have ha := (h.finite (k+1)).div_const (R^2)
  have hh := integral_mono (h.finite k) (((cutPower k R).integrable _).add ha)
    (cutPower_lift k hR)
  simp only [Pi.add_apply] at hh
  rw [integral_add ((cutPower k R).integrable _) ha,integral_div] at hh
  exact hh.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (h.bound _) (sq_nonneg _)))

lemma readCap_limit (k : ℕ) {v : ℝ} (h : ∀ R, readCap k R ν ≤ v) :
    Integrable (fun x : ℝ => x^(2*k)) (ν:Measure ℝ) ∧ evenMoment ν k ≤ v := by
  let f (n : ℕ) (x : ℝ) := cutPower k n x
  have hi (n : ℕ) : Integrable (f n) (ν:Measure ℝ) := (cutPower k n).integrable _
  have hg (x : ℝ) : Monotone fun n => f n x := by
    intro i j h
    exact min_le_min le_rfl (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ i)
      (Nat.cast_le.mpr h) _)
  have ht (x : ℝ) : Tendsto (fun n => f n x) atTop (𝓝 (x^(2*k))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (eventually_ge_atTop |x|)]
      with n hn
    have he := pow_le_pow_left₀ (abs_nonneg _) hn (2*k)
    rw [(even_two_mul _).pow_abs] at he
    exact (min_eq_left he).symm
  have hf := integrable_by_increase (μ := (ν:Measure ℝ)) (by fun_prop) (even_nn k)
    (fun n x => le_min (even_nn k x) (even_nn k n)) hi ht (fun n => h n) hg
  exact ⟨hf,le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hi hf
    (Eventually.of_forall hg) (Eventually.of_forall ht)) fun n => h n⟩

variable {α : Type} {l : Filter α} [l.NeBot] {X : α → Spectrum}
lemma cap_lim (hx : Tendsto X l (𝓝 ν)) (hc : ∀ᶠ i in l, Capped (X i))
    (k : ℕ) {v : ℝ} (h : Tendsto (fun i => evenMoment (X i) k) l (𝓝 v)) :
    Integrable (fun x : ℝ => x^(2*k)) (ν:Measure ℝ) ∧ evenMoment ν k = v := by
  have ht (R : ℝ) : Tendsto (readCap k R ∘ X) l (𝓝 (readCap k R ν)) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hx (cutPower k R)
  have hi := readCap_limit (ν := ν) k (v := v) fun R =>
    le_of_tendsto_of_tendsto (ht R) h (hc.mono fun _ g => readCap_le g k R)
  refine ⟨hi.1,le_antisymm hi.2 ?_⟩
  have he (R : ℝ) (hR : 0 < R) : v ≤ evenMoment ν k + momentCap (k+1) / R^2 := by
    have hh := le_of_tendsto_of_tendsto h ((ht R).add_const (momentCap (k+1) / R^2))
      (hc.mono fun _ g => readCap_error g k hR)
    exact hh.trans (add_le_add (integral_mono ((cutPower k R).integrable _) hi.1
      (cutPower_le k R)) le_rfl)
  have hr : Tendsto (fun R : ℝ => momentCap (k+1) / R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht' := hr.const_add (evenMoment ν k)
  rw [add_zero] at ht'
  exact ge_of_tendsto ht'
    ((eventually_gt_atTop (0:ℝ)).mono he)

end Thermal
