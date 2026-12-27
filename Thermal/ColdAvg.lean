module

public import Thermal.Pave

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {α : Type} {l : Filter α} {μ : ℝ} {L : ℕ} [NeZero L]

lemma via_zero {f g : α → ℝ} {x : ℝ} (h : Tendsto g l (𝓝 0))
    (k : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ i in l, |f i - x| ≤ ε + C * g i) :
    Tendsto f l (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C,hC⟩ := k (ε/2) (half_pos hε)
  have ht := h.const_mul C
  rw [mul_zero] at ht
  filter_upwards [hC,ht.eventually (gt_mem_nhds (half_pos hε))] with i hi hf
  rw [Real.dist_eq]
  linarith

lemma ref_bill (L : ℕ) [NeZero L] : bill (clearRow L) (refState L) = 1 := by
  have he (c : Color) (j : Fin L) : (refState L).obs (numOp ((strand L c).ann j)) = 0 :=
    Ensemble.killed _ (ground_kill c j)
  simp [bill,defects,clearRow,countQ,he]

lemma therm_bill (μ β : ℝ) :
    (traceM μ β L).avg (fun x => bill x.2 (eigenM μ x) / L) =
    (1 + defectCount μ β L + ∑ c, 2 * excCount μ β L c) / L := by
  simp only [div_eq_mul_inv,Law.mul',bill,Law.add,Law.const,Law.sum,Law.mul,defectCount,excCount]

variable {M : α → ℕ} [∀ i, NeZero (M i)] {β : α → ℝ}

omit [∀ i, NeZero (M i)] in
lemma size_inv (hm : Tendsto M l atTop) :
    Tendsto (fun i => 1 / (M i:ℝ)) l (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp hm

lemma vanish_defects (hμ : InWindow μ) (hb : Tendsto β l atTop) :
    Tendsto (fun i => defectCount μ (β i) (M i) / M i) l (𝓝 0) := by
  have he := tendsto_const_nhds (x := Real.log 32) |>.div_atTop hb
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (defectCount_nonneg ..) (Lpos _).le) ?_ he
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  have h := defect_small hμ hi (M i)
  rw [div_le_iff₀ (Lpos _),div_mul_eq_mul_div,mul_comm (Real.log 32)]
  linarith [defectCount_nonneg μ (β i) (M i)]

lemma vanish_ex (hμ : InWindow μ) (hm : Tendsto M l atTop)
    (hb : Tendsto β l atTop) (c : Color) :
    Tendsto (fun i => excCount μ (β i) (M i) c / M i) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun y hy => Eventually.of_forall (fun i => hy.trans_le
    (div_nonneg (Law.pos _ fun _ => countQ_nn _ _) (Lpos _).le)), fun y hy => ?_⟩
  let r := y/4
  have hr : 0 < r := by unfold r; positivity
  have hi := (size_inv hm).const_mul 2
  have ht := (((size_inv hm).const_mul 16).add
    ((tendsto_const_nhds (x := Real.log 32)).div_atTop hb)).div_const r
  have h := hi.add ht
  simp only [mul_zero,zero_add,zero_div] at h
  filter_upwards [h.eventually (gt_mem_nhds (half_pos hy)),
    hb.eventually (eventually_gt_atTop 0)] with i h₁ h₂
  have hn := Lpos (M i)
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (thermal_count hμ h₂ hr c (L := M i)) hn.le)
  calc
    _ = 2*r + (2*(1/(M i:ℝ)) + (16*(1/(M i:ℝ)) + Real.log 32/β i)/r) := by
      field_simp
      ring
    _ < y := by dsimp only [r] at *; linarith

lemma vanish_bill (hμ : InWindow μ) (hm : Tendsto M l atTop)
    (hb : Tendsto β l atTop) :
    Tendsto (fun i => (traceM μ (β i) (M i)).avg
      fun x => bill x.2 (eigenM μ x) / M i) l (𝓝 0) := by
  have h := ((size_inv hm).add (vanish_defects (M := M) hμ hb)).add
    (tendsto_finsetSum Finset.univ (fun c _ => (vanish_ex hμ hm hb c).const_mul 2))
  simpa only [therm_bill,add_div,Finset.sum_div,mul_zero,Finset.sum_const_zero,add_zero,
    mul_div_assoc] using h

def hotMom (μ β : ℝ) (n L : ℕ) [NeZero L] :=
  (traceM μ β L).avg (fun x => column μ n x.2 (eigenM μ x) false)
def refMom (μ : ℝ) (n L : ℕ) [NeZero L] (t : Bool) :=
  column μ n (clearRow L) (refState L) t

lemma thermal_sample (hμ : InWindow μ) (hm : Tendsto M l atTop)
    (hb : Tendsto β l atTop) {v : ℝ} {n : ℕ}
    (hv : Tendsto (Scene.sample μ n) Scene.cold (𝓝 v)) :
    Tendsto (fun i => hotMom μ (β i) n (M i)) l (𝓝 v) := by
  apply via_zero (vanish_bill hμ hm hb)
  intro ε he
  obtain ⟨C,_,hi⟩ := column_limit hμ n hv he
  refine ⟨C,Eventually.of_forall fun i => ?_⟩
  let w := traceM μ (β i) (M i)
  let f (x : StateM (M i)) := column μ n x.2 (eigenM μ x) false
  have h := (w.abs_le (fun x => f x - v)).trans (w.mono fun x => hi _ x.2 (eigenM μ x) false)
  rw [Law.sub,Law.const,Law.add,Law.const,Law.mul] at h
  exact h

lemma reference_sample (hμ : InWindow μ) (hm : Tendsto M l atTop)
    {v : ℝ} {n : ℕ} (hv : Tendsto (Scene.sample μ n) Scene.cold (𝓝 v)) (t : α → Bool) :
    Tendsto (fun i => refMom μ n (M i) (t i)) l (𝓝 v) := by
  apply via_zero (size_inv hm)
  intro ε he
  obtain ⟨C,_,hi⟩ := column_limit hμ n hv he
  refine ⟨C,Eventually.of_forall fun i => ?_⟩
  simpa only [refMom,ref_bill] using hi (M i) (clearRow _) (refState _) (t i)

end Thermal
