module

public import Thermal.FlowSum

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {p : Colored} {s : Parts} {i : ℕ} {c : Color}

def partPower (s : Parts) (k : ℕ) := ∑ i ∈ s, (i:ℝ)^(k+1)
def colorPower (u : Color × ℕ) (p : Colored) := partPower (p u.1) u.2

lemma power_nn (s : Parts) (k : ℕ) : 0 ≤ partPower s k :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma fall_power (hs : ProperParts s) (hi : i ∈ s) (hd : down s i ≠ 0) (k : ℕ) :
    partPower (descend s i) k =
      partPower s k - ((i:ℝ)^(k+1) - (i-1:ℝ)^(k+1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hs.pos hi).ne'
  have hn : i ∉ s := fun h => hd (down_collision hs hi h)
  rw [partPower,partPower,← Finset.sum_erase_add s _ hi,Nat.cast_succ,
    add_sub_cancel_right,descend,Nat.succ_sub_one]
  split
  · have ht : i = 0 := by omega
    simp [ht]
  rw [Finset.sum_insert (by simp [hn])]
  ring

lemma unit_loss (k : ℕ) {x : ℝ} (h : 1 ≤ x) :
    x^(k+1) - (x-1)^(k+1) ≤ ((k:ℝ)+1)*x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self x one_pos.le) (k+1)
    rw [Nat.cast_succ,pow_succ x (k+1),pow_succ (x-1) (k+1)]
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ x by linarith),pow_succ x k,
      congrArg (fun y => (k:ℝ)*y) (pow_succ x k)]

lemma fall_power_le (hs : ProperParts s) (hi : i ∈ s) (hd : down s i ≠ 0) (k : ℕ) :
    partPower (descend s i) k ≤ partPower s k := by
  have hh : (1:ℝ) ≤ i := by exact_mod_cast hs.pos hi
  rw [fall_power hs hi hd]
  exact sub_le_self _ (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hh)
    (sub_le_self _ one_pos.le) _))

lemma colorPower_le (h : legal p) (hi : i ∈ p c) (hd : down (p c) i ≠ 0) (u : Color × ℕ) :
    colorPower u (below p c i) ≤ colorPower u p := by
  rw [colorPower,colorPower,below]
  by_cases he : u.1 = c
  · rw [he,Function.update_self];exact fall_power_le (h c) hi hd _
  rw [Function.update_of_ne he]

lemma loss_bound (hs : ProperParts s) (k : ℕ) :
    (∑ i ∈ s, down s i * (partPower s k - partPower (descend s i) k)) ≤
      ((k:ℝ)+1) * partPower s k := by
  have hb := down_bias hs (fun j => (j:ℝ)^k)
    (fun j l h => pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _)
  have he : (∑ i ∈ s, down s i * (i:ℝ)^k) ≤ partPower s k := by
    simpa only [partPower,pow_succ'] using hb
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases hd : down s i = 0
  · simp [hd]
  rw [fall_power hs hi hd,sub_sub_cancel,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (unit_loss k (by exact_mod_cast hs.pos hi)) (down_nn hs hi)

lemma color_loss (hp : legal p) (u : Color × ℕ) :
    outgoingMean p (fun q => colorPower u p - colorPower u q) ≤
      ((u.2:ℝ)+1) * colorPower u p := by
  rw [outgoingMean,Finset.sum_eq_single u.1]
  · simpa only [colorPower,below,Function.update_self] using loss_bound (hp u.1) u.2
  · exact fun c _ h => Finset.sum_eq_zero fun i _ =>
      by simp [colorPower,below,Function.update_of_ne h.symm]
  simp

abbrev Powers := List (Color × ℕ)
def monomial (m : Powers) (p : Colored) := (m.map fun u => colorPower u p).prod
def totalPower (m : Powers) := (m.map fun u => u.2 + 1).sum

@[simp] lemma mono_nil (p : Colored) : monomial [] p = 1 := by simp [monomial]
@[simp] lemma total_nil : totalPower [] = 0 := by simp [totalPower]
@[simp] lemma mono_cons (u : Color × ℕ) (m : Powers) (p : Colored) :
    monomial (u::m) p = colorPower u p * monomial m p := by simp [monomial]
@[simp] lemma total_cons (u : Color × ℕ) (m : Powers) :
    totalPower (u::m) = u.2+1+totalPower m := by simp [totalPower]
lemma mono_nn (m : Powers) (p : Colored) : 0 ≤ monomial m p := by
  induction m with
  | nil => simp
  | cons u m ih => rw [mono_cons];exact mul_nonneg (power_nn _ _) ih
lemma mono_le (hp : legal p) (hi : i ∈ p c) (hd : down (p c) i ≠ 0) (m : Powers) :
    monomial m (below p c i) ≤ monomial m p := by
  induction m with
  | nil => simp
  | cons u m ih =>
    rw [mono_cons,mono_cons]
    exact mul_le_mul (colorPower_le hp hi hd u) ih (mono_nn _ _) (power_nn _ _)

lemma mono_loss (hp : legal p) (m : Powers) :
    outgoingMean p (fun q => monomial m p - monomial m q) ≤
      (totalPower m:ℝ) * monomial m p := by
  induction m with
  | nil => simp [outgoingMean]
  | cons u m ih =>
    have ha := mul_le_mul_of_nonneg_left (color_loss hp u) (mono_nn m p)
    have hb := mul_le_mul_of_nonneg_left ih (show 0 ≤ colorPower u p from power_nn _ _)
    refine le_trans ?_ ((add_le_add ha hb).trans ?_)
    · unfold outgoingMean
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i hi => ?_
      by_cases hd : down (p c) i = 0
      · simp [hd]
      rw [mono_cons,mono_cons]
      have h1 := sub_nonneg.mpr (colorPower_le hp hi hd u)
      have h2 := sub_nonneg.mpr (mono_le hp hi hd m)
      linarith [mul_nonneg (down_nn (hp c) hi) (mul_nonneg h1 h2)]
    rw [mono_cons,total_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

lemma mono_drift (hp : legal p) (m : Powers) :
    ((degree p:ℝ) - totalPower m) * monomial m p ≤ outgoingMean p (monomial m) := by
  have h := mono_loss hp m
  simp only [outgoingMean,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,colors_out hp] at h
  unfold outgoingMean
  linarith

end Thermal
