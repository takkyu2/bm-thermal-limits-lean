module

public import Thermal.Bracket

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def stride (m : ℕ) : ℕ := 8*(m+1)
instance stride_ne (m : ℕ) : NeZero (stride m) := ⟨by unfold stride; omega⟩
lemma stride_top : Tendsto stride atTop atTop := by
  apply tendsto_atTop_mono (f:=id) _ tendsto_id
  intro m; change m ≤ 8*(m+1); omega

def stepLevel (m : ℕ) (s : ℝ) := ⌈s*stride m⌉₊
def stairs (m : ℕ) (f : ℝ → ℝ) (s : ℝ) :=
  stride m * block (stride m) f (stepLevel m s)

lemma step_bounds (m : ℕ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) :
    0 < stepLevel m s ∧ 8*stepLevel m s ≤ stride m := by
  have hp := hs.1
  have ht := Lpos (stride m)
  refine ⟨Nat.ceil_pos.mpr (mul_pos hp ht),Nat.mul_le_mul_left 8 (Nat.ceil_le.mpr ?_)⟩
  calc
    s * stride m ≤ (1:ℝ)/8*stride m := mul_le_mul_of_nonneg_right hs.2 ht.le
    _ = ((m+1:ℕ):ℝ) := by unfold stride; push_cast; ring

lemma step_scale (m : ℕ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) :
    (stepLevel m s:ℝ)/stride m ∈ scales := by
  refine ⟨by positivity, (div_le_iff₀ (Lpos _)).mpr ?_⟩
  have : 8*(stepLevel m s:ℝ) ≤ stride m := by exact_mod_cast (step_bounds m hs).2
  linarith

lemma step_top {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m => stepLevel m s) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop.comp stride_top).const_mul_atTop hs)

lemma step_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m => (stepLevel m s:ℝ)/stride m) atTop (𝓝 s) := by
  have ht := (mesh_limit.comp stride_top).const_add s
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun m => (le_div_iff₀ (Lpos (stride m))).mpr (Nat.le_ceil _)) ?_
  intro m
  have hp := Lpos (stride m)
  apply (div_le_iff₀ hp).mpr
  change (⌈s*stride m⌉₊:ℝ) ≤ (s + 1/(stride m:ℝ))*stride m
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  exact (Nat.ceil_lt_add_one (mul_pos hs hp).le).le

lemma stairs_meas (m : ℕ) (f : ℝ → ℝ) : Measurable (stairs m f) :=
  (measurable_of_countable (fun n => stride m * block (stride m) f n)).comp
    (measurable_id'.mul measurable_const).nat_ceil

lemma stairs_int (m : ℕ) (f : ℝ → ℝ) :
    (∫ s in Ioc (0:ℝ) (1/8), stairs m f s) =
    ∑ k ∈ Finset.range (m+1), block (stride m) f (k+1) := by
  let a (k : ℕ) : ℝ := (k:ℝ)/stride m
  have hp := Lpos (stride m)
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a (m+1) = 1/8 := by
    unfold a; rw [div_eq_div_iff hp.ne' (by norm_num)]
    unfold stride; push_cast; ring
  have ha (k : ℕ) : a k ≤ a (k+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast k.le_succ) hp.le
  have he (k : ℕ) (x : ℝ) (hx : x ∈ Ioc (a k) (a (k+1))) :
      stairs m f x = stride m * block (stride m) f (k+1) := by
    have hh : stepLevel m x = k+1 := by
      rw [stepLevel,Nat.ceil_eq_iff (Nat.succ_ne_zero k),Nat.succ_sub_one]
      exact ⟨(div_lt_iff₀ hp).mp hx.1,(le_div_iff₀ hp).mp hx.2⟩
    rw [stairs,hh]
  have hi (k : ℕ) : IntervalIntegrable (stairs m f) volume (a k) (a (k+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha k)]
    exact (integrableOn_const (C:= (stride m:ℝ)*block (stride m) f (k+1))
      measure_Ioc_lt_top.ne).congr_fun (fun x hx => (he k x hx).symm) measurableSet_Ioc
  have hu := intervalIntegral.sum_integral_adjacent_intervals (n:=m+1) (fun k _ => hi k)
  rw [h0,h1,intervalIntegral.integral_of_le (by norm_num)] at hu
  rw [← hu]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_of_le (ha k),
    setIntegral_congr_fun measurableSet_Ioc
      (g:=fun _ => stride m * block (stride m) f (k+1)) (fun x hx => he k x hx),
    ← intervalIntegral.integral_of_le (ha k),intervalIntegral.integral_const,smul_eq_mul]
  unfold a
  push_cast
  field_simp
  ring

end Thermal
