module

public import Thermal.Envelope

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {n L : ℕ} [NeZero L] {f : ℝ → ℝ} {p q : Colored}

def termPlus (L : ℕ) [NeZero L] (f : ℝ → ℝ) (p q : Colored) (x : ℝ) :=
  Real.pi/4 * baseFactor L * (L*omegaR (joined L p q)) * f (omegaR (joined L p q)) *
    multiW p * multiW q * Real.exp (softSum L p q + x)

lemma term_base (hf : ∀ x, 0 ≤ f x) (L : ℕ) [NeZero L] (p q : Colored) :
    0 ≤ Real.pi/4 * baseFactor L * (L*omegaR (joined L p q)) * f (omegaR (joined L p q)) *
    multiW p * multiW q := by
  have := omegaR_pos (joined L p q)
  have := hf (omegaR (joined L p q))
  have := multiW_pos p
  have := multiW_pos q
  unfold baseFactor
  positivity

lemma termPlus_mono (hf : ∀ x, 0 ≤ f x) (L : ℕ) [NeZero L] (p q : Colored) :
    Monotone (termPlus L f p q) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_right h _)) (term_base hf _ _ _)

lemma term_exact (f : ℝ → ℝ) (hp : p ∈ level n) (hq : q ∈ level n) (hl : 8*n ≤ L) :
    L * contribution L f p q = termPlus L f p q (errorSum L p + errorSum L q) := by
  have h : 2*n < L := by have := NeZero.ne L; omega
  simp only [contribution,joined_prob (level_short hp h) (level_short hq h),termPlus,baseFactor,← base_scale]
  ring

lemma approx_exact (hf : Continuous f) (C : ℝ) (hn : 0 < n) (hl : 8*n ≤ L) :
    blockApprox f C ((n:ℝ)/L,sizeData L,levelData n) =
      ∑ p ∈ level n, ∑ q ∈ level n, termPlus L f p q (C * mesh L) := by
  let t := ((n:ℝ)/L,sizeData L,levelData n)
  have hF : Continuous (sample f C t) :=
    (sample_cont hf C).comp (continuous_const.prodMk continuous_id')
  change Real.pi/4 * baseFactor L * ((n:ℝ)*halfCoeff n^2) *
    (∫ z, sample f C t z ∂(pairLaw n:Measure ShapePair)) = _
  rw [pair_integral _ _ hF,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have eh := energy_fin hp hq hn (L:=L) (by omega)
  have ep := psi_fin (level_iff.mp hp).2 (level_iff.mp hq).2 hn hl
  have ha : (L:ℝ)*omegaR (joined L p q) =
      n*(pairSpeed ((n:ℝ)/L) (shapeAt n p,shapeAt n q) + L*dGap L*mesh n) := by
    rw [eh,softEnergy,mesh]
    have h₀ := Lpos L
    have h₁ : 0 < (n:ℝ) := by positivity
    field_simp; ring
  simp only [sample,t,sizeData,levelData,termPlus,ha,ep,← eh]
  have h₂ := half_pos' n
  field_simp

lemma tiny_errors : ∃ C : ℝ, ∀ L n : ℕ, 8*n ≤ L → ∀ p ∈ level n, ∀ q ∈ level n,
    |errorSum L p + errorSum L q| ≤ C * mesh L := by
  obtain ⟨C,hC,he⟩ := full_error_bound
  refine ⟨C,?_⟩
  intro L n hl p hp q hq
  apply (abs_add_le _ _).trans
  apply (add_le_add (he L n (by omega) p hp) (he L n (by omega) q hq)).trans
  by_cases hz : L = 0
  · simp [hz,mesh]
  have hL : (0:ℝ) < L := by positivity
  have hb : 2*(n:ℝ) ≤ L := by exact_mod_cast (show 2*n ≤ L by omega)
  unfold mesh
  field_simp
  nlinarith

lemma block_compare (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x) :
    ∃ C : ℝ, ∀ L : ℕ, [NeZero L] → ∀ n : ℕ, 0 < n → 8*n ≤ L →
      L*block L f n ∈ Icc (blockApprox f (-C) ((n:ℝ)/L,sizeData L,levelData n))
                           (blockApprox f C ((n:ℝ)/L,sizeData L,levelData n)) := by
  obtain ⟨C,hC⟩ := tiny_errors
  refine ⟨C,?_⟩
  intro L hL n hn hl
  rw [approx_exact hf (-C) hn hl,approx_exact hf C hn hl,block,Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [term_exact f hp hq hl,neg_mul]
    exact termPlus_mono h₀ _ _ _ (abs_le.mp (hC L n hl p hp q hq)).1
  · refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [term_exact f hp hq hl]
    exact termPlus_mono h₀ _ _ _ (abs_le.mp (hC L n hl p hp q hq)).2

end Thermal
