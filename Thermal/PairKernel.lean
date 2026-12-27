module

public import Thermal.Derivative

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

abbrev Kernel2 := ℝ → ℝ → ℝ

def pairKernel (K : Kernel2) (s : ℝ) (w : SiteShape × SiteShape) :=
  if w.1.1 = w.2.1 then s^2 * K (s*w.1.2.val) (s*w.2.2.val) else 0

def quad (K : Kernel2) (s : ℝ) (z : ShapePair) :=
  ∫ w, pairKernel K s w ∂(z.1.prob.prod z.2.prob:Measure (SiteShape × SiteShape))

lemma pairKernel_cont {K : Kernel2} (hk : Continuous K.uncurry) :
    Continuous (Function.uncurry (pairKernel K)) := by
  have he : Continuous (fun i : Color × Color => if i.1 = i.2 then (1:ℝ) else 0) :=
    continuous_of_discreteTopology
  have hu := he.comp (f:=fun z : ℝ × SiteShape × SiteShape =>
    (z.2.1.1,z.2.2.1)) (by fun_prop)
  have ha := hk.comp (f:=fun z : ℝ × SiteShape × SiteShape =>
    (z.1*z.2.1.2.val,z.1*z.2.2.2.val)) (by fun_prop)
  convert hu.mul ((continuous_fst.pow 2).mul ha) using 1
  ext z
  simp [Function.uncurry,pairKernel,ite_mul]

lemma quad_cont {K : Kernel2} (hk : Continuous K.uncurry) :
    Continuous (Function.uncurry (quad K)) := by
  exact int_both (fun z : ℝ × ShapePair => pairKernel K z.1)
    ((pairKernel_cont hk).comp (f:=fun p : (ℝ × ShapePair) × SiteShape × SiteShape =>
      (p.1.1,p.2)) (by fun_prop))
    (ProbabilityMeasure.continuous_prod.comp
      ((prob_cont.comp (continuous_fst.comp continuous_snd)).prodMk
       (prob_cont.comp (continuous_snd.comp continuous_snd))))

def kSame := evenKernel smoothSin (3/2)
def kCross (u v : ℝ) := -evenKernel smoothCos (3/4) u v
lemma kSame_cont : Continuous kSame.uncurry := sin_regular.kernel_cont (by norm_num)
lemma kCross_cont : Continuous kCross.uncurry := (cos_regular.kernel_cont (by norm_num)).neg

def psi (s : ℝ) (z : ShapePair) := quad kSame s (z.1,z.1) +
  quad kSame s (z.2,z.2) + 2*quad kCross s z
lemma psi_cont : Continuous (Function.uncurry psi) :=
  (((quad_cont kSame_cont).comp (f:=fun z : ℝ × ShapePair => (z.1,z.2.1,z.2.1)) (by fun_prop)).add
   ((quad_cont kSame_cont).comp (f:=fun z : ℝ × ShapePair => (z.1,z.2.2,z.2.2)) (by fun_prop))).add
     (continuous_const.mul (quad_cont kCross_cont))

@[simp] lemma psi_zero (z : ShapePair) : psi 0 z = 0 := by simp [psi,quad,pairKernel]

lemma quad_fin {K F : Kernel2} (hk : Continuous K.uncurry)
    (he : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v ≤ 1/4 → K u v * u * v = F u v)
    {L n : ℕ} {p q : Colored} (hp : degree p = n) (hq : degree q = n)
    (hn : 0 < n) (hl : 8*n ≤ L) :
    quad K ((n:ℝ)/L) (shapeAt n p,shapeAt n q) =
      ∑ c, ∑ i ∈ p c, ∑ j ∈ q c, F ((i:ℝ)/L) ((j:ℝ)/L) := by
  let s := (n:ℝ)/L
  let a := ((shapeAt n p).prob:Measure SiteShape)
  let b := ((shapeAt n q).prob:Measure SiteShape)
  have hi : Integrable (pairKernel K s) (a.prod b) :=
    continuous_int ((pairKernel_cont hk).comp (continuous_const.prodMk continuous_id')) _
  change (∫ w, pairKernel K s w ∂a.prod b) = _
  rw [integral_prod _ hi]
  unfold a b
  rw [shape_int hp hn]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
  rw [shape_int hq hn,Finset.sum_eq_single c,Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hu := (member_le hi).trans_eq hp
    have hv := (member_le hj).trans_eq hq
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hs (k : ℕ) : s*((k:ℝ)/n) = (k:ℝ)/L := by unfold s; field_simp
    simp only [pairKernel,ite_true,unitPart_val hu,unitPart_val hv,hs]
    have hb : (i:ℝ)/L + (j:ℝ)/L ≤ 1/4 := by
      rw [← add_div,div_le_iff₀ hL]
      have : 4*((i:ℝ)+j) ≤ L := by exact_mod_cast (show 4*(i+j) ≤ L by omega)
      linarith
    rw [← he _ _ (by positivity) (by positivity) hb]
    unfold s
    field_simp
  · intro c' _ hc
    exact Finset.sum_eq_zero fun j _ => by simp [pairKernel,Ne.symm hc]
  · simp

lemma psi_fin {L n : ℕ} {p q : Colored} (hp : degree p = n) (hq : degree q = n)
    (hn : 0 < n) (hl : 8*n ≤ L) :
    psi ((n:ℝ)/L) (shapeAt n p,shapeAt n q) = softSum L p q := by
  have h₁ (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1/4) :
      kSame u v * u * v = softSame u v :=
    sin_regular.kernel_eq smoothSin_neg hu hv (by linarith)
  have h₂ (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1/4) :
      kCross u v * u * v = softCross u v := by
    rw [kCross,neg_mul,neg_mul,cos_regular.kernel_eq smoothCos_neg hu hv (by linarith),
      neg_sub,softCross]
  rw [psi,quad_fin kSame_cont h₁ hp hp hn hl,quad_fin kSame_cont h₁ hq hq hn hl,
    quad_fin kCross_cont h₂ hp hq hn hl]
  rfl

end Thermal
