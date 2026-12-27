module

public import Thermal.Smooth

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def gridAvg (L : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ i : Fin L, ∑ j : Fin L, f (((i.val:ℝ)-j.val)/L+t)

def mesh (L : ℕ) := 1/(L:ℝ)
lemma mesh_limit : Tendsto mesh atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
lemma mesh_nn (L : ℕ) : 0 ≤ mesh L := by unfold mesh; positivity

variable {L : ℕ} {f : ℝ → ℝ}
lemma grid_even (hf : ∀ x, f (-x) = f x) (t : ℝ) :
    gridAvg L f (-t) = gridAvg L f t := by
  rw [gridAvg,gridAvg,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [show ((j.val:ℝ)-i.val)/L + -t = -(((i.val:ℝ)-j.val)/L+t) by ring,hf]

lemma grid_dev (i j : Fin L) : |((i.val:ℝ)-j.val)/L|+mesh L ≤ 1 := by
  have hi : (i.val:ℝ)+1 ≤ L := by exact_mod_cast i.isLt
  have hj : (j.val:ℝ)+1 ≤ L := by exact_mod_cast j.isLt
  have hL : 0 < (L:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [mesh,abs_div,abs_of_pos hL,← add_div,div_le_iff₀ hL,one_mul,← le_sub_iff_add_le,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]

lemma grid_edge (L : ℕ) [NeZero L] (hf : ∀ x, f (-x) = f x) :
    gridAvg L f (mesh L) - gridAvg L f 0 = f 1 - f 0 := by
  have he (j : Fin L) :
      (∑ i : Fin L, f (((i.val:ℝ)-j.val)/L+mesh L)) -
        (∑ i : Fin L, f (((i.val:ℝ)-j.val)/L+0)) =
        f (((L:ℝ)-j.val)/L) - f (j.val/L) := by
    let g (n : ℕ) := f (((n:ℝ)-j.val)/L)
    have hh (i : Fin L) : f (((i.val:ℝ)-j.val)/L+mesh L) -
        f (((i.val:ℝ)-j.val)/L+0) = g (i.val+1) - g i.val := by
      unfold g
      rw [add_zero,mesh,← add_div,Nat.cast_succ]
      ring_nf
    rw [← Finset.sum_sub_distrib]
    simp only [hh]
    rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1)-g i),Finset.sum_range_sub]
    simp [g,neg_div,hf]
  rw [gridAvg,gridAvg,Finset.sum_comm,Finset.sum_comm (f:=fun (i j : Fin L) =>
        f (((i.val:ℝ)-j.val)/L+0)),← Finset.sum_sub_distrib]
  simp only [he,Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (Fin.revPerm (n:=L)) (fun j => f (((L:ℝ)-j.val)/L)),
    ← Finset.sum_sub_distrib]
  let g (n : ℕ) := f ((n:ℝ)/L)
  have hh (i : Fin L) :
      f (((L:ℝ)-(Fin.revPerm i).val)/L) - f (i.val/L) = g (i.val+1)-g i.val := by
    have hj : i.rev.val + (i.val+1) = L := by rw [Fin.val_rev]; omega
    have hk : (i.rev.val:ℝ) + ((i.val+1:ℕ):ℝ) = L := by exact_mod_cast hj
    rw [show (Fin.revPerm i).val = i.rev.val by rfl,show (L:ℝ)-i.rev.val = ((i.val+1:ℕ):ℝ) by
      linarith]
  simp only [hh]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1)-g i),Finset.sum_range_sub]
  simp [g,(Lpos L).ne']

lemma grid_curv (hf : RegularOn f (3/2)) (he : ∀ x, f (-x)=f x) {h : ℝ}
    (h0 : 0 ≤ h) (hu : h ≤ mesh L) :
    (∑ i : Fin L, ∑ j : Fin L, central f (3/2) (((i.val:ℝ)-j.val)/L) h) * h^2 =
      2 * (gridAvg L f h - gridAvg L f 0) := by
  calc
    _ = gridAvg L f h + gridAvg L f (-h) - 2*gridAvg L f 0 := by
      simp only [gridAvg,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,
        Finset.sum_mul,add_zero,← sub_eq_add_neg]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact hf.central_eq h0 (by linarith [grid_dev i j])
    _ = _ := by rw [grid_even he]; ring

lemma grid_error (L : ℕ) [NeZero L] (hf : RegularOn f (3/2)) (he : ∀ x, f (-x)=f x) :
    gridAvg L f 0 - gridAvg L f (mesh L/2) + (f 1-f 0)/4 =
      (∑ i : Fin L, ∑ j : Fin L,
        (central f (3/2) (((i.val:ℝ)-j.val)/L) (mesh L) -
         central f (3/2) (((i.val:ℝ)-j.val)/L) (mesh L/2))) * (mesh L)^2 / 8 := by
  have ht := grid_curv (L:=L) hf he (mesh_nn L) le_rfl
  have hh := grid_curv (L:=L) hf he (div_nonneg (mesh_nn L) (by norm_num : (0:ℝ) ≤ 2)) (half_le_self (mesh_nn L))
  rw [grid_edge L he] at ht
  simp only [Finset.sum_sub_distrib]
  linarith

lemma central_uniform (hf : RegularOn f (3/2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ x : ℝ, |x| ≤ 1 →
      |central f (3/2) x (mesh L) - central f (3/2) x (mesh L/2)| < ε := by
  have hu := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).uniformContinuousOn_of_continuous
    (hf.central_cont (by norm_num)).continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [mesh_limit.eventually (gt_mem_nhds hδ),mesh_limit.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with L h1 h2
  intro x hx
  have hn := mesh_nn L
  have hy : x ∈ Icc (-1:ℝ) 1 := abs_le.mp hx
  rw [← Real.dist_eq]
  apply h (x,mesh L) ⟨hy,hn,h2.le⟩ (x,mesh L/2) ⟨hy,div_nonneg hn (by norm_num),by linarith⟩
  rw [Prod.dist_eq]
  simp only [dist_self,max_lt_iff,Real.dist_eq]
  exact ⟨hδ,abs_lt.mpr (by constructor <;> linarith)⟩

lemma grid_limit (hf : RegularOn f (3/2)) (he : ∀ x, f (-x)=f x) :
    Tendsto (fun L => gridAvg L f 0 - gridAvg L f (mesh L/2))
      atTop (𝓝 (-(f 1-f 0)/4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [central_uniform hf hε,eventually_gt_atTop 0] with L hu hL
  let _ : NeZero L := ⟨hL.ne'⟩
  have hb (i j : Fin L) :=
    hu (((i.val:ℝ)-j.val)/L) (by linarith [grid_dev i j,mesh_nn L])
  rw [Real.dist_eq,neg_div,sub_neg_eq_add,grid_error L hf he,abs_div,abs_mul,
    abs_of_nonneg (sq_nonneg (mesh L)),abs_of_pos (by norm_num : (0:ℝ)<8)]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)) (by norm_num))
  refine lt_of_le_of_lt (b := (∑ _i : Fin L, ∑ _j : Fin L, ε) * mesh L^2/8) ?_ ?_
  · gcongr with i
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => (hb i j).le
  have hn := Lpos L
  simp [mesh]
  field_simp
  linarith

end Thermal
