module

public import Thermal.Marks

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [T2Space (ProbabilityMeasure X)] {J : Type}

lemma test_determine (G : J → C(X,ℝ))
    (hm : ∀ i j, G i * G j = 0 ∨ ∃ k, G k = G i * G j)
    (hs : ∀ x y : X, (∀ i, G i x = G i y) → x = y)
    {μ ν : ProbabilityMeasure X} (h : ∀ i, meanFun μ (G i) = meanFun ν (G i)) :
    μ = ν := by
  let T := insert 0 (insert 1 (range G))
  apply determine_prob T (by simp [T])
  · intro f hf g hg
    simp only [T,Set.mem_insert_iff,Set.mem_range] at hf hg
    rcases hf with rfl|rfl|⟨i,rfl⟩
    · simp [T]
    · rw [one_mul]; exact hg
    rcases hg with rfl|rfl|⟨j,rfl⟩
    · simp [T]
    · simp [T]
    rcases hm i j with hz|⟨k,hk⟩
    · simp [hz,T]
    rw [← hk]; exact Or.inr (Or.inr ⟨k,rfl⟩)
  · intro x y hne
    obtain ⟨i,hi⟩ := not_forall.mp (mt (hs x y) hne)
    exact ⟨G i,Or.inr (Or.inr ⟨i,rfl⟩),hi⟩
  intro f hf
  simp only [T,Set.mem_insert_iff,Set.mem_range] at hf
  rcases hf with rfl|rfl|⟨i,rfl⟩
  · simp
  · simp [meanFun_eq]
  exact h _

lemma marked_mul (u v : Color × ℕ) :
    markedPower u * markedPower v = 0 ∨ ∃ w, markedPower w = markedPower u * markedPower v := by
  by_cases h : u.1 = v.1
  · right
    refine ⟨(u.1,u.2+v.2),?_⟩
    ext p
    by_cases he : p.1 = v.1 <;> simp [markedPower,h,he,pow_add]
  left
  ext p
  by_cases he : p.1 = u.1
  · simp [markedPower,he,h]
  simp [markedPower,he]

lemma marked_sep (x y : SiteShape) (h : ∀ u, markedPower u x = markedPower u y) : x = y := by
  have hh := h (x.1,0)
  have he : x.1 = y.1 := by
    by_contra hn
    simp [markedPower,Ne.symm hn] at hh
  exact Prod.ext he (Subtype.ext (by simpa [markedPower,he] using h (x.1,1)))

lemma shape_sep (x y : Shape) (h : ∀ u, shapePower u x = shapePower u y) : x = y :=
  test_determine markedPower marked_mul marked_sep (μ:=x.prob) (ν:=y.prob) h

def shapeProduct (m : Powers) : C(Shape,ℝ) := (m.map shapePower).prod
lemma law_determine {μ ν : ProbabilityMeasure Shape}
    (h : ∀ m, meanFun μ (shapeProduct m) = meanFun ν (shapeProduct m)) : μ = ν := by
  apply test_determine shapeProduct _ _ h
  · exact fun a b => Or.inr ⟨a++b,by simp [shapeProduct,List.prod_append]⟩
  exact fun x y he => shape_sep x y fun u => by simpa [shapeProduct] using he [u]

lemma mean_cluster {P : ℕ → ProbabilityMeasure Shape} {μ : ProbabilityMeasure Shape}
    (h : MapClusterPt μ atTop P) (f : C(Shape,ℝ)) {v : ℝ}
    (ht : Tendsto (fun n => meanFun (P n) f) atTop (𝓝 v)) :
    meanFun μ f = v := by
  let l := 𝓝 μ ⊓ map P atTop
  have _ : NeBot l := h
  have ha : Tendsto (fun ν => meanFun ν f) l (𝓝 (meanFun μ f)) :=
    (cont_mean f).continuousAt.mono_left inf_le_left
  have hb : Tendsto (fun ν => meanFun ν f) l (𝓝 v) :=
    (tendsto_map'_iff.mpr ht).mono_left inf_le_right
  exact tendsto_nhds_unique ha hb

lemma shape_weak (P : ℕ → ProbabilityMeasure Shape)
    (h : ∀ m, ∃ v, Tendsto (fun n => meanFun (P n) (shapeProduct m)) atTop (𝓝 v)) :
    ∃ μ, Tendsto P atTop (𝓝 μ) := by
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.exists_clusterPt (f:=map P atTop) (by simp)
  refine ⟨μ,tendsto_nhds_of_unique_mapClusterPt fun ν hν => law_determine fun m => ?_⟩
  obtain ⟨v,hv⟩ := h m
  exact (mean_cluster hν _ hv).trans (mean_cluster hμ _ hv).symm

end Thermal
