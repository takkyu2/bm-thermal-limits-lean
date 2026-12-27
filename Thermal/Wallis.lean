module

public import Thermal.Single

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def halfCoeff (n : ℕ) := ∏ j ∈ Finset.range n, ((j:ℝ)+1/2)/(j+1)

@[simp] lemma half_zero : halfCoeff 0 = 1 := by simp [halfCoeff]
lemma half_pos' (n : ℕ) : 0 < halfCoeff n :=
  Finset.prod_pos (fun _ _ => by positivity)
lemma half_succ (n : ℕ) :
    halfCoeff (n+1) = halfCoeff n * ((n+1/2)/(n+1)) := Finset.prod_range_succ ..

lemma half_wallis (n : ℕ) : (halfCoeff n)^2 * (2*n+1) * Real.Wallis.W n = 1 := by
  induction n with
  | zero => simp [Real.Wallis.W]
  | succ n ih =>
    rw [half_succ,Real.Wallis.W_succ,Nat.cast_succ]
    convert ih using 1
    field_simp
    ring

def wallError (n : ℕ) := Real.log (Real.pi / 2 / Real.Wallis.W n)
lemma wall_eq (n : ℕ) :
    wallError n = Real.log Real.pi + 2*Real.log (halfCoeff n) + Real.log (n+1/2) := by
  have hh : Real.pi/2 / Real.Wallis.W n =
      Real.pi * (halfCoeff n)^2 * (n+1/2) := by
    rw [div_eq_iff (Real.Wallis.W_pos n).ne']
    linear_combination -Real.pi/2 * half_wallis n
  have hn := (half_pos' n).ne'
  rw [wallError,hh,Real.log_mul (mul_ne_zero Real.pi_pos.ne' (pow_ne_zero _ hn)) (by positivity),
    Real.log_mul Real.pi_pos.ne' (pow_ne_zero _ hn),Real.log_pow]
  norm_num

lemma wall_limit : Tendsto wallError atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x:=Real.pi/2)).div Real.Wallis.tendsto_W_nhds_pi_div_two
    Real.pi_div_two_pos.ne'
  rw [div_self Real.pi_div_two_pos.ne'] at hh
  unfold wallError
  simpa using hh.log one_ne_zero

lemma half_limit : Tendsto (fun n : ℕ => (n:ℝ) * halfCoeff n ^ 2) atTop (𝓝 (1/Real.pi)) := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_add
      tendsto_const_nhds
  have hu := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht)).div
      (Real.Wallis.tendsto_W_nhds_pi_div_two.const_mul 2)
        (show 2*(Real.pi/2) ≠ 0 by positivity)
  rw [sub_zero,show 2*(Real.pi/2) = Real.pi by ring] at hu
  refine hu.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply]
  have hh := Real.Wallis.W_pos n
  field_simp
  linear_combination -2*(n:ℝ) * half_wallis n

lemma wall_diff (n : ℕ) :
    wallError n - wallError (n+1) = Real.log (((2*(n:ℝ)+2)/(2*n+1)) * ((2*n+2)/(2*n+3))) := by
  rw [wallError,wallError,Real.log_div Real.pi_div_two_pos.ne' (Real.Wallis.W_pos n).ne',
    Real.log_div Real.pi_div_two_pos.ne' (Real.Wallis.W_pos (n+1)).ne',
    Real.Wallis.W_succ,Real.log_mul (Real.Wallis.W_pos n).ne' (by positivity)]
  ring

def quarterRec (n : ℕ) := (1/4:ℝ) / n
lemma quarter_limit : Tendsto quarterRec atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
lemma quarter_nn (n : ℕ) : 0 ≤ quarterRec n := by unfold quarterRec; positivity

lemma wall_upper_diff {n : ℕ} (h : 0 < n) :
    wallError n - wallError (n+1) ≤ quarterRec n - quarterRec (n+1) := by
  rw [wall_diff]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  unfold quarterRec
  push_cast
  field_simp
  nlinarith

lemma wall_lower_diff (n : ℕ) :
    quarterRec (n+1) - quarterRec (n+2) ≤ wallError n - wallError (n+1) := by
  rw [wall_diff]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  unfold quarterRec
  push_cast
  field_simp
  nlinarith

lemma wall_lower (n : ℕ) : quarterRec (n+1) ≤ wallError n := by
  have hm : Monotone (fun k => quarterRec (k+1) - wallError k) := by
    apply monotone_nat_of_le_succ
    intro k
    linarith [wall_lower_diff k]
  have ht := hm.ge_of_tendsto ((quarter_limit.comp (tendsto_add_atTop_nat 1)).sub wall_limit) n
  simpa using ht

lemma wall_upper {n : ℕ} (hn : 0 < n) : wallError n ≤ quarterRec n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hm : Monotone (fun k => wallError (k+1) - quarterRec (k+1)) := by
    apply monotone_nat_of_le_succ
    intro k
    linarith [wall_upper_diff (Nat.succ_pos k)]
  have ht := hm.ge_of_tendsto ((wall_limit.sub quarter_limit).comp (tendsto_add_atTop_nat 1)) n
  simpa using ht

lemma log_quarters {n : ℕ} (h : 0 < n) :
    quarterRec (n+1) ≤ (Real.log (n+1) - Real.log n)/4 ∧
      (Real.log (n+1) - Real.log n)/4 ≤ quarterRec n := by
  rw [← Real.log_div (by positivity) (by positivity)]
  have hx : 0 < (n+1:ℝ)/n := by positivity
  unfold quarterRec
  push_cast
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hx)
      (by norm_num : (0:ℝ) ≤ 4))
    field_simp
    linarith
  refine le_trans (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hx)
    (by norm_num : (0:ℝ) ≤ 4)) ?_
  field_simp
  linarith

lemma amplitude_converges (g : ℕ → ℝ)
    (hg : ∀ n, g (n+1) = g n - wallError n) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => g n + Real.log n /4) atTop (𝓝 a) := by
  let f (n : ℕ) := g (n+1) + Real.log ((n:ℝ)+1)/4
  let t (n : ℕ) := quarterRec (n+1)
  have ha (n : ℕ) : -(t n-t (n+1)) ≤ f (n+1)-f n ∧ f (n+1)-f n ≤ t n-t (n+1) := by
    obtain ⟨h1,h2⟩ := log_quarters (Nat.succ_pos n)
    rw [Nat.cast_succ] at h1 h2
    simp only [f,t,Nat.cast_succ,hg (n+1)]
    constructor <;> linarith [wall_lower (n+1),wall_upper (Nat.succ_pos n)]
  have hm : Monotone (fun i => f i - t i) :=
    monotone_nat_of_le_succ fun i => by linarith [(ha i).1]
  have hn : Antitone (fun i => f i + t i) :=
    antitone_nat_of_succ_le fun i => by linarith [(ha i).2]
  have hb : BddAbove (range (fun i => f i - t i)) := by
    refine ⟨f 0 + t 0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact le_trans (by linarith [show 0 ≤ t n from quarter_nn _]) (hn (Nat.zero_le n))
  have ht := (tendsto_atTop_ciSup hm hb).add (quarter_limit.comp (tendsto_add_atTop_nat 1))
  refine ⟨⨆ i, f i - t i,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simpa [f,t,Function.comp_def] using ht

end Thermal
