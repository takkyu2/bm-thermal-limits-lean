module

public import Thermal.Join

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L] {p q : Colored} {S : QuadSet L}

lemma side_lower (hp : lightParts L p) :
    8*degree p/(L:ℝ) ≤ sideEnergy L p := by
  simp only [degree,partSize,Nat.cast_sum,Finset.mul_sum,Finset.sum_div,sideEnergy,partEnergy]
  exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i hi =>
    disp_left (by positivity) (by exact_mod_cast (hp c i hi).2.le)

lemma joined_lower (hp : lightParts L p) (hq : lightParts L q)
    (he : omegaR (joined L p q) < 1) : 8*(degree p + degree q) < L := by
  rw [joined_energy hp hq] at he
  have hh : 8*((degree p:ℝ)+degree q)/L < 1 := by
    rw [mul_add,add_div]
    linarith [side_lower hp,side_lower hq,dGap_pos L]
  exact_mod_cast (div_lt_one (Lpos L)).mp hh

lemma energy_member (S : QuadSet L) {c : Color} {i : Fin L} (hi : i ∈ S c) :
    Wire.disp L (ram i) ≤ omegaR S := by
  apply le_trans _ (Finset.single_le_sum (f:=fun c => gapR L (S c))
    (fun _ _ => (gap_positive _).le) (Finset.mem_univ c))
  rw [gap_eq]
  exact (Finset.single_le_sum (f:=fun j => Wire.disp L (ram j))
    (fun _ _ => disp_nn (ram_nn _) (ram_hi _).le) hi).trans
    (le_add_of_nonneg_left (by have := dGap_pos L;unfold dGap at this; linarith))

lemma light_unfold (h : S ∈ bareModes L) (he : omegaR S < 1) :
    lightParts L (west S) ∧ lightParts L (east S) ∧ joined L (west S) (east S) = S := by
  have hu (c : Color) : twoEnds (S c) := by
    intro i hi
    have hg : i ≠ 0 := fun he => bare_iff.mp h c (he ▸ hi)
    refine ⟨hg,?_⟩
    intro hm
    have hh : 2*ram i = L := by unfold ram;exact_mod_cast hm
    have hs : 8*ram i/L = 4 := by
      rw [div_eq_iff (Lpos L).ne'];linarith
    linarith [disp_left (ram_nn _) hh.le,energy_member S hi]
  exact ⟨fun c => (unpack_ends (hu c)).1,fun c => (unpack_ends (hu c)).2.1,
    funext fun c => (unpack_ends (hu c)).2.2⟩

lemma light_equal (hp : lightParts L p) (hq : lightParts L q)
    (he : omegaR (joined L p q) < 1) (hw : wind (joined L p q) = 1) :
    degree p = degree q := by
  have hh : 8*((degree p:ℝ)+degree q)<L := by exact_mod_cast joined_lower hp hq he
  rw [joined_wind hp hq] at hw
  by_contra hx
  have hn : (degree p:ℝ) ≠ degree q := by exact_mod_cast hx
  exact ωne_one (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn))
    (abs_lt.mpr (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (degree p),
      Nat.cast_nonneg (α:=ℝ) (degree q)])) hw

end Thermal
