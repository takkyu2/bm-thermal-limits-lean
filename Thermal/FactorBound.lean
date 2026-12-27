module

public import Thermal.Factor

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma single_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L n : ℕ), 2*n ≤ L →
    |singleError L n| ≤ C * n * mesh L ^ 2 := by
  let f (p : ℝ × ℝ) := |central smoothCos (3/4) p.1 p.2 - central smoothSin (3/2) p.1 p.2|
  have hc : Continuous f :=
    ((cos_regular.central_cont (by norm_num)).sub (sin_regular.central_cont (by norm_num))).abs
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).bddAbove_image hc.continuousOn
  refine ⟨max M 0/4,by positivity,?_⟩
  intro L n hn
  rw [singleError]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ _j ∈ Finset.range n, max M 0 * (mesh L/2)^2) ?_ ?_
  · apply Finset.sum_le_sum
    intro j hj
    have hi := Finset.mem_range.mp hj
    have h1 : (j:ℝ)+1 ≤ L := by exact_mod_cast (by omega : j+1 ≤ L)
    have h2 : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hx : ((j:ℝ)+1/2)/L ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one h2).mpr (by linarith)⟩
    have hy : mesh L/2 ∈ Icc (0:ℝ) 1 := by
      unfold mesh
      exact ⟨by positivity,by field_simp;linarith [Nat.cast_nonneg (α:=ℝ) j]⟩
    rw [oneError,abs_mul,abs_of_nonneg (sq_nonneg (mesh L/2))]
    exact mul_le_mul_of_nonneg_right
      ((hM (mem_image_of_mem f (mk_mem_prod hx hy))).trans (le_max_left _ _)) (sq_nonneg _)
  simp
  ring_nf
  exact le_rfl

variable {L : ℕ} [NeZero L]
def softSame (x y : ℝ) := smoothSin (x-y) - smoothSin (x+y)
def softCross (x y : ℝ) := smoothCos (x+y) - smoothCos (x-y)

lemma single_done {n : ℕ} (h0 : 0 < n) (hn : 2*n ≤ L) :
    logSingle L n = Real.log (massOne n) +
      softSame ((n:ℝ)/L) ((n:ℝ)/L) + singleError L n := by
  have he : smoothSin (2*((n:ℝ)/L)) = smoothCos ((n:ℝ)/L) + smoothSin ((n:ℝ)/L) := by
    have hp : (0:ℝ) < n := by exact_mod_cast h0
    have hh : (n:ℝ) < L := by exact_mod_cast (by omega : n < L)
    have hu := arc_sin hp hh
    have hv := arc_cos hp.le hh
    have hr : (n:ℝ)/L*(Real.pi/2)=n*arc L := by unfold arc;ring
    rw [smoothSin,smoothCos,smoothSin,mul_assoc,hr,
      Real.sinc_of_ne_zero (mul_pos (by norm_num) (mul_pos hp (arc_pos L))).ne',
      Real.sinc_of_ne_zero (mul_pos hp (arc_pos L)).ne',Real.sin_two_mul,
      ← Real.log_mul hv.ne' (div_ne_zero hu.ne' (mul_pos hp (arc_pos L)).ne')]
    congr 1
    have := arc_pos L
    field_simp
  rw [single_est h0 hn,softSame,sub_self,smoothSin_zero,← two_mul,he]
  ring

def logRatio (n m : ℕ) := Real.log ((n:ℝ)-m) - Real.log ((n:ℝ)+m)
lemma pair_split {n m : ℕ} (hne : n ≠ m) (hn : 2*n ≤ L) (hm : 2*m ≤ L) :
    pairS L n m = logRatio n m + softSame ((n:ℝ)/L) ((m:ℝ)/L) := by
  have hx : 2*(n:ℝ) ≤ L := by exact_mod_cast hn
  have hy : 2*(m:ℝ) ≤ L := by exact_mod_cast hm
  have hl := Lpos L
  have hq : (0:ℝ)<n+m := by exact_mod_cast (by omega : 0<n+m)
  rw [pairS,split_sin (sub_ne_zero.mpr (by exact_mod_cast hne))
      (abs_lt.mpr (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m])),
    split_sin hq.ne' (by rw [abs_of_pos hq];linarith),softSame,logRatio,sub_div,add_div]
  ring

lemma opposite_split (x y : ℝ) :
    pairS L x (L-y) = softCross (x/L) (y/L) := by
  rw [pairS_edge,pairC,split_cos,split_cos,softCross,add_div,sub_div]; ring

end Thermal
