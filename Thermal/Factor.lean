module

public import Thermal.Curve

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]

def massOne (n : ℕ) := halfCoeff n ^ 2 / 2
lemma massOne_pos (n : ℕ) : 0 < massOne n :=
  half_pos (pow_pos (half_pos' n) 2)
lemma log_massOne (n : ℕ) :
    Real.log (massOne n) = -Real.log 2 + 2*(∑ j ∈ Finset.range n, deltaHalf j) := by
  rw [massOne,Real.log_div (pow_ne_zero _ (half_pos' n).ne') (by norm_num),Real.log_pow,log_half,
    Fin.sum_univ_eq_sum_range (fun i => deltaHalf i),Nat.cast_ofNat]
  ring

lemma factor_split {j : ℕ} (hj : j < L) :
    factorLog L (j+1) = deltaHalf j +
      (smoothCos ((j:ℝ)/L) - smoothCos (((j:ℝ)+1/2)/L) +
        smoothSin (((j:ℝ)+1/2)/L) - smoothSin (((j:ℝ)+1)/L)) := by
  have he : (j:ℝ)+1 ≤ L := by exact_mod_cast hj
  have hn := Nat.cast_nonneg (α:=ℝ) j
  rw [factorLog,add_sub_cancel_right,show (j:ℝ)+1-1/2=j+1/2 by ring,split_cos,split_cos,
    split_sin (x:=j+1/2) (by positivity) (abs_lt.mpr (by constructor <;> linarith)),
    split_sin (x:=(j:ℝ)+1) (by positivity) (abs_lt.mpr (by constructor <;> linarith)),deltaHalf]
  ring

def oneError (L j : ℕ) :=
  (central smoothCos (3/4) (((j:ℝ)+1/2)/L) (mesh L/2) -
    central smoothSin (3/2) (((j:ℝ)+1/2)/L) (mesh L/2)) * (mesh L/2)^2

def singleError (L n : ℕ) := ∑ j ∈ Finset.range n, oneError L j

lemma factor_error {j : ℕ} (hj : 2*(j+1) ≤ L) :
    2*factorLog L (j+1) = 2*deltaHalf j +
      ((smoothCos ((j:ℝ)/L) + smoothSin ((j:ℝ)/L)) -
        (smoothCos (((j:ℝ)+1)/L) + smoothSin (((j:ℝ)+1)/L))) + oneError L j := by
  have hn := Lpos L
  have hh : |((j:ℝ)+1/2)/L| + mesh L/2 ≤ 3/4 := by
    rw [abs_of_pos (by positivity),mesh]
    have hh : 2*((j:ℝ)+1) ≤ L := by exact_mod_cast hj
    field_simp
    linarith
  have hl := div_nonneg (mesh_nn L) (by norm_num : (0:ℝ) ≤ 2)
  have hc := cos_regular.central_eq hl hh
  have hs := sin_regular.central_eq (x:=((j:ℝ)+1/2)/L) hl (by linarith)
  rw [show ((j:ℝ)+1/2)/L+mesh L/2 = ((j:ℝ)+1)/L by unfold mesh;ring,
    show ((j:ℝ)+1/2)/L-mesh L/2 = (j:ℝ)/L by unfold mesh;ring] at hc hs
  rw [factor_split (by omega),oneError]
  linarith

lemma single_est {n : ℕ} (h0 : 0 < n) (hn : 2*n ≤ L) :
    logSingle L n = Real.log (massOne n) -
      (smoothCos ((n:ℝ)/L) + smoothSin ((n:ℝ)/L)) + singleError L n := by
  let f (j : ℕ) := smoothCos ((j:ℝ)/L) + smoothSin ((j:ℝ)/L)
  rw [log_single h0 (by omega),log_massOne,Finset.mul_sum]
  have he (j : ℕ) (hj : j ∈ Finset.range n) :
      2*factorLog L (j+1) = 2*deltaHalf j + (f j - f (j+1)) + oneError L j := by
    rw [Finset.mem_range] at hj
    simpa only [f,Nat.cast_succ] using factor_error (L:=L) (j:=j) (by omega)
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_range_sub',← Finset.mul_sum,show f 0 = 0 by simp [f]]
  unfold f singleError
  ring

end Thermal
