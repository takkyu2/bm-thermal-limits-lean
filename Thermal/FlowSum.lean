module

public import Thermal.BoxEdge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

abbrev Pointed := Σ _ : Colored, ℕ
def incoming (c : Color) (z : Pointed) :=
  multiW z.1 * up (z.1 c) z.2
def outgoing (c : Color) (z : Pointed) :=
  multiW z.1 * down (z.1 c) z.2
def movedUp (c : Color) (z : Pointed) : Pointed := ⟨above z.1 c z.2,z.2+1⟩
def movedDown (c : Color) (z : Pointed) : Pointed := ⟨below z.1 c z.2,z.2-1⟩
def lowerEdges (n : ℕ) (c : Color) := (level n).sigma fun p => insert 0 (p c)
def upperEdges (n : ℕ) (c : Color) := (level (n+1)).sigma fun p => p c

variable {n : ℕ} {c : Color} {z : Pointed}
lemma moveUp_ok (hz : z ∈ lowerEdges n c) (h : incoming c z ≠ 0) :
    movedUp c z ∈ upperEdges n c ∧ movedDown c (movedUp c z) = z ∧
      outgoing c (movedUp c z) = incoming c z := by
  obtain ⟨p,i⟩ := z
  obtain ⟨hp,hi⟩ := Finset.mem_sigma.mp hz
  change i ∈ insert 0 (p c) at hi
  have he : i+1 ∉ p c := fun hh => h (by simp [incoming,up_collision hh])
  obtain ⟨hu,hv,hw,ht⟩ := rise_edge hp hi he
  exact ⟨Finset.mem_sigma.mpr ⟨hu,hv⟩,by simp [movedDown,movedUp,hw],ht⟩

lemma moveDown_ok (hz : z ∈ upperEdges n c) (h : outgoing c z ≠ 0) :
    movedDown c z ∈ lowerEdges n c ∧ movedUp c (movedDown c z) = z ∧
      outgoing c z = incoming c (movedDown c z) := by
  obtain ⟨p,i⟩ := z
  obtain ⟨hp,hi⟩ := Finset.mem_sigma.mp hz
  change i ∈ p c at hi
  have he : down (p c) i ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨hu,hv,hw,hi',ht⟩ := fall_edge hp hi he
  exact ⟨Finset.mem_sigma.mpr ⟨hu,hv⟩,by simp [movedDown,movedUp,hw,hi'],ht⟩

lemma edge_sum (n : ℕ) (c : Color) (f : Colored → ℝ) :
    (∑ p ∈ level n, ∑ i ∈ insert 0 (p c), multiW p * up (p c) i * f p) =
    ∑ p ∈ level (n+1), ∑ i ∈ p c, multiW p * down (p c) i * f (below p c i) := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  change (∑ z ∈ lowerEdges n c, incoming c z * f z.1) =
      ∑ z ∈ upperEdges n c, outgoing c z * f (movedDown c z).1
  refine Finset.sum_bij_ne_zero (fun z _ _ => movedUp c z)
    (fun z hz h => (moveUp_ok hz (left_ne_zero_of_mul h)).1) ?_ ?_ ?_
  · intro x hx h y hy k he
    have hh := congrArg (movedDown c) he
    rwa [(moveUp_ok hx (left_ne_zero_of_mul h)).2.1,(moveUp_ok hy (left_ne_zero_of_mul k)).2.1] at hh
  · intro z hz h
    obtain ⟨hm,hi,hv⟩ := moveDown_ok hz (left_ne_zero_of_mul h)
    rw [hv] at h
    exact ⟨_,hm,h,hi⟩
  intro z hz h
  obtain ⟨_,hi,hv⟩ := moveUp_ok hz (left_ne_zero_of_mul h)
  rw [hi,hv]

def outgoingMean (p : Colored) (f : Colored → ℝ) :=
  ∑ c, ∑ i ∈ p c, down (p c) i * f (below p c i)

def sumAt (n : ℕ) (f : Colored → ℝ) := ∑ p ∈ level n, multiW p * f p
def averageAt (n : ℕ) (f : Colored → ℝ) := sumAt n f / halfCoeff n

lemma flow_sum (n : ℕ) (f : Colored → ℝ) :
    (n+1/2:ℝ) * sumAt n f = sumAt (n+1) (fun p => outgoingMean p f) := by
  have ht := Finset.sum_congr (show (Finset.univ : Finset Color) = _ from rfl) (fun c _ => edge_sum n c f)

  unfold sumAt outgoingMean
  rw [Finset.mul_sum]
  calc
    _ = ∑ p ∈ level n, ∑ c, ∑ i ∈ insert 0 (p c), multiW p * up (p c) i * f p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hl,hd⟩ := level_iff.mp hp
      rw [← hd,← colors_in hl]
      simp only [← Finset.sum_mul,← Finset.mul_sum]
      ring
    _ = ∑ c, ∑ p ∈ level (n+1), ∑ i ∈ p c, multiW p * down (p c) i * f (below p c i) :=
      Finset.sum_comm.trans ht
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum,mul_assoc]

def emptyColor : Colored := fun _ => ∅
@[simp] lemma level_zero : level 0 = {emptyColor} := by
  ext p
  rw [level_iff,Finset.mem_singleton]
  constructor
  · rintro ⟨hp,hd⟩
    funext c
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have he := member_le hi
    have hh := (hp c).pos hi
    omega
  rintro rfl
  simp [legal,ProperParts,emptyColor,degree,partSize]

@[simp] lemma multi_empty : multiW emptyColor = 1 := by
  simp [multiW,emptyColor,partWeight]

lemma total_weight (n : ℕ) : ∑ p ∈ level n, multiW p = halfCoeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := flow_sum n (fun _ => 1)
    simp only [sumAt,outgoingMean,mul_one,ih] at hh
    have he (p : Colored) (hp : p ∈ level (n+1)) :
        multiW p * (∑ c, ∑ i ∈ p c, down (p c) i) = multiW p * ((n:ℝ)+1) := by
      obtain ⟨hl,hd⟩ := level_iff.mp hp
      rw [colors_out hl,hd,Nat.cast_succ]
    rw [Finset.sum_congr rfl he,← Finset.sum_mul] at hh
    rw [half_succ,← mul_div_assoc,eq_div_iff (by positivity),← hh,mul_comm]

lemma average_one (n : ℕ) : averageAt n (fun _ => 1) = 1 := by
  simp [averageAt,sumAt,total_weight,(half_pos' n).ne']

lemma sum_at_nn (n : ℕ) {f : Colored → ℝ} (h : ∀ p ∈ level n, 0 ≤ f p) :
    0 ≤ sumAt n f :=
  Finset.sum_nonneg fun p hp => mul_nonneg (multiW_pos p).le (h p hp)

lemma average_nn (n : ℕ) {f : Colored → ℝ} (h : ∀ p ∈ level n, 0 ≤ f p) :
    0 ≤ averageAt n f := div_nonneg (sum_at_nn n h) (half_pos' n).le

end Thermal
