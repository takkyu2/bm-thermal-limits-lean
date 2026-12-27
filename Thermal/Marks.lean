module

public import Thermal.PolySpan

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {Y : Type} [TopologicalSpace Y]

lemma mean_both : Continuous (fun p : ProbabilityMeasure X × C(X,ℝ) => meanFun p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have ht : Tendsto (fun q : ProbabilityMeasure X × C(X,ℝ) => meanFun q.1 (q.2 - p.2)) (𝓝 p) (𝓝 0) := by
    have hh : Tendsto (fun q : ProbabilityMeasure X × C(X,ℝ) => ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
      simpa using ((continuous_snd.sub (continuous_const (y:=p.2))).norm.tendsto p)
    exact squeeze_zero_norm (fun q => mean_bound _ _) hh
  have hs := ht.add (((cont_mean p.2).comp continuous_fst).tendsto p)
  simpa [Function.comp_def,Pi.add_def,ContinuousAt,map_sub] using hs

lemma int_both (F : Y → X → ℝ) (h : Continuous F.uncurry)
    {m : Y → ProbabilityMeasure X} (hm : Continuous m) :
    Continuous (fun y => ∫ x, F y x ∂(m y : Measure X)) := by
  let A : C(Y × X,ℝ) := ⟨F.uncurry,h⟩
  exact mean_both.comp (hm.prodMk A.curry.continuous)

abbrev SiteShape := Color × unitInterval
def Shape := ProbabilityMeasure SiteShape

instance : TopologicalSpace Shape := inferInstanceAs (TopologicalSpace (ProbabilityMeasure SiteShape))
instance : CompactSpace Shape := inferInstanceAs (CompactSpace (ProbabilityMeasure SiteShape))
instance : T2Space Shape := inferInstanceAs (T2Space (ProbabilityMeasure SiteShape))
instance : TopologicalSpace.PseudoMetrizableSpace Shape :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ProbabilityMeasure SiteShape))
instance : MeasurableSpace Shape := borel Shape
instance : BorelSpace Shape := ⟨rfl⟩

def Shape.prob (x : Shape) : ProbabilityMeasure SiteShape := x
lemma prob_cont : Continuous Shape.prob := continuous_id

def markedPower (u : Color × ℕ) : C(SiteShape,ℝ) where
  toFun p := if p.1 = u.1 then (p.2.val)^u.2 else 0
  continuous_toFun := by
    have h : Continuous (fun i : Color => if i = u.1 then (1:ℝ) else 0) := continuous_of_discreteTopology
    convert (h.comp (continuous_fst (X:=Color) (Y:=unitInterval))).mul
      ((continuous_subtype_val.comp continuous_snd).pow u.2) using 1
    funext x
    simp [ite_mul]

def shapePower (u : Color × ℕ) : C(Shape,ℝ) :=
  ⟨fun x => meanFun x.prob (markedPower u),(cont_mean _).comp prob_cont⟩

end Thermal
