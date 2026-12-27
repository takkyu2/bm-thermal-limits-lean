module

public import Thermal.ShapeTests

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {X J : Type} [MeasurableSpace X]

def discreteLaw (s : Finset J) (w : J → ℝ) (x : J → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) : ProbabilityMeasure X :=
  ⟨∑ i ∈ s, (w i).toNNReal • Measure.dirac (x i), by
    constructor
    simp only [sum_apply,smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _)]
    change (∑ i ∈ s, ((w i).toNNReal:ENNReal)*1) = 1
    simp only [mul_one]
    change (∑ i ∈ s, ENNReal.ofReal (w i)) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg h0,h1,ENNReal.ofReal_one]⟩

lemma discrete_int [MeasurableSingletonClass X] (s : Finset J) (w : J → ℝ) (x : J → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (f : X → ℝ) :
    ∫ y, f y ∂(discreteLaw s w x h0 h1:Measure X) = ∑ i ∈ s, w i * f (x i) := by
  change ∫ y, f y ∂(∑ i ∈ s, (w i).toNNReal • Measure.dirac (x i)) = _
  rw [integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [integral_smul_nnreal_measure,integral_dirac,NNReal.smul_def,smul_eq_mul,
        Real.coe_toNNReal (w i) (h0 i hi)]
  intro i _
  exact (integrable_dirac (by simp)).smul_measure_nnreal

def unitPart (n i : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one ((i:ℝ)/n)
lemma unitPart_val {n i : ℕ} (h : i ≤ n) : (unitPart n i).val = (i:ℝ)/n := by
  by_cases hn : n = 0
  · simp [unitPart,hn]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [unitPart,projIcc_of_mem zero_le_one (show (i:ℝ)/n ∈ Icc (0:ℝ) 1 from
    ⟨by positivity,(div_le_one hn').mpr (by exact_mod_cast h)⟩)]

def partSites (p : Colored) := Finset.univ.sigma p
def ratioPart (n : ℕ) (u : Σ _:Color, ℕ) := (u.2:ℝ)/n
def markedSite (n : ℕ) (u : Σ _:Color, ℕ) : SiteShape := (u.1,unitPart n u.2)

lemma packed_one {p : Colored} {n : ℕ} (hp : degree p = n) (hn : 0 < n) :
    ∑ u ∈ partSites p, ratioPart n u = 1 := by
  rw [partSites,Finset.sum_sigma]
  simp only [ratioPart,← Finset.sum_div]
  rw [div_eq_iff (by positivity),one_mul]
  simpa only [degree,partSize,Nat.cast_sum] using congrArg (Nat.cast (R:=ℝ)) hp

def shapeAt (n : ℕ) (p : Colored) : Shape := by
  exact if h : degree p = n ∧ 0 < n then
    discreteLaw (partSites p) (ratioPart n) (markedSite n)
      (fun _ _ => by unfold ratioPart; positivity) (packed_one h.1 h.2)
    else (⟨Measure.dirac (0,0),by infer_instance⟩ : ProbabilityMeasure SiteShape)

lemma shape_int {n : ℕ} {p : Colored} (hp : degree p = n) (hn : 0 < n) (f : SiteShape → ℝ) :
    (∫ x, f x ∂((shapeAt n p).prob:Measure SiteShape)) =
    ∑ c, ∑ i ∈ p c, (i:ℝ)/n * f (c,unitPart n i) := by
  unfold Shape.prob shapeAt
  erw [dite_eq_left (And.intro hp hn)]
  rw [discrete_int,partSites,Finset.sum_sigma]
  rfl

lemma shape_moment {n : ℕ} {p : Colored} (hp : degree p = n) (hn : 0 < n) (u : Color × ℕ) :
    shapePower u (shapeAt n p) = colorPower u p / (n:ℝ)^(u.2+1) := by
  change meanFun (shapeAt n p).prob (markedPower u) = _
  rw [meanFun_eq,shape_int hp hn,Finset.sum_eq_single u.1]
  · rw [colorPower,partPower,Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he := unitPart_val ((member_le hi).trans_eq hp)
    simp [markedPower,he,pow_succ',div_pow,div_mul_div_comm]
  · exact fun c _ h => Finset.sum_eq_zero fun i _ => by simp [markedPower,h]
  simp

lemma shape_monomial {n : ℕ} {p : Colored} (hp : degree p = n) (hn : 0 < n) (m : Powers) :
    shapeProduct m (shapeAt n p) = monomial m p / (n:ℝ)^totalPower m := by
  induction m with
  | nil => simp [shapeProduct]
  | cons u m ih =>
    rw [show shapeProduct (u::m) = shapePower u * shapeProduct m by simp [shapeProduct],
      ContinuousMap.mul_apply,ih,shape_moment hp hn,mono_cons,total_cons,pow_add _ (u.2+1),div_mul_div_comm]

def partitionLaw (n : ℕ) := discreteLaw (level n) (fun p => multiW p / halfCoeff n)
  (shapeAt n) (fun p _ => (div_pos (multiW_pos p) (half_pos' n)).le)
  (by rw [← Finset.sum_div,total_weight,div_self (half_pos' n).ne'])

lemma law_int (n : ℕ) (f : Shape → ℝ) :
    (∫ x, f x ∂(partitionLaw n:Measure Shape)) =
    ∑ p ∈ level n, multiW p / halfCoeff n * f (shapeAt n p) := by
  rw [partitionLaw,discrete_int]

lemma law_moment (n : ℕ) (hn : 0 < n) (m : Powers) :
    meanFun (partitionLaw n) (shapeProduct m) = averageAt n (monomial m)/(n:ℝ)^totalPower m := by
  rw [meanFun_eq,law_int,averageAt,sumAt,Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [shape_monomial (level_iff.mp hp).2 hn]
  ring

lemma partition_weak :
    ∃ μ : ProbabilityMeasure Shape, Tendsto partitionLaw atTop (𝓝 μ) := by
  apply shape_weak
  intro m
  obtain ⟨y,hy⟩ := mono_limit m
  exact ⟨y,hy.congr' ((eventually_gt_atTop 0).mono fun n hn => (law_moment n hn m).symm)⟩

abbrev ShapePair := Shape × Shape
def pairLaw (n : ℕ) := (partitionLaw n).prod (partitionLaw n)
lemma pair_weak : ∃ μ : ProbabilityMeasure ShapePair, Tendsto pairLaw atTop (𝓝 μ) := by
  obtain ⟨μ,hμ⟩ := partition_weak
  exact ⟨μ.prod μ,(ProbabilityMeasure.continuous_prod.tendsto (μ,μ)).comp
    (hμ.prodMk_nhds hμ)⟩

lemma pair_integral (n : ℕ) (F : ShapePair → ℝ) (hF : Continuous F) :
    (∫ x, F x ∂(pairLaw n:Measure ShapePair)) =
    ∑ p ∈ level n, ∑ q ∈ level n, multiW p/halfCoeff n * (multiW q/halfCoeff n) *
      F (shapeAt n p,shapeAt n q) := by
  have hi := continuous_int hF (pairLaw n:Measure ShapePair)
  change Integrable F ((partitionLaw n:Measure Shape).prod (partitionLaw n:Measure Shape)) at hi
  rw [show (pairLaw n:Measure ShapePair) =
    (partitionLaw n:Measure Shape).prod (partitionLaw n:Measure Shape) from rfl,
    integral_prod _ hi,law_int]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [law_int,Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [mul_assoc]

end Thermal
