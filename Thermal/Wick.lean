module

public import Thermal.Scene

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

structure Letter where
  c : Color
  q : ℤ
  b : Bool

namespace Scene

abbrev Ops := (s : Scene) → Op (Row s.len)
def ix (s : Scene) (m : Letter) := halfM (s.loc m.q) m.b
def majorOp (s : Scene) (m : Letter) := (strand s.len m.c).χ (s.ix m)
def annih (s : Scene) (m : Letter) := (strand s.len m.c).front (s.ix m)
def offset (m : Letter) : ℤ := 2*m.q + if m.b then 1 else 0
def valOp (s : Scene) (l : List Letter) := (l.map s.majorOp).prod
def pair (m n : Letter) (s : Scene) := contraction s.len ((s.ix n).val - ((s.ix m).val:ℝ))

lemma index_offset (m : Letter) :
    ∀ᶠ s in cold, ((s.ix m).val:ℤ) = 2*s.origin.val + offset m := by
  filter_upwards [coord m.q] with s hs
  cases h : m.b <;> simp [ix,halfM,h,evenM,oddM,offset] <;> omega

lemma pair_limit (m n : Letter) :
    Tendsto (pair m n) cold (𝓝 (contractLimit ((offset n:ℝ) - offset m))) := by
  apply ((contraction_limit _).comp long).congr'
  filter_upwards [index_offset m,index_offset n] with s hm hn
  simp only [pair,Function.comp_apply]
  congr 1
  have h : offset n - offset m = ((s.ix n).val:ℤ) - (s.ix m).val := by omega
  exact_mod_cast h

lemma vanish (m : Letter) :
    Tendsto (fun s : Scene => s.state.obs (numOp (s.annih m))) cold (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall
    (fun s => hx.trans_le (s.state.positive (s.annih m))),fun x hx => ?_⟩
  filter_upwards [spot m.q hx] with s hs
  let F (c : Color) (b : Bool) :=
    s.state.obs (numOp ((strand s.len c).front (halfM (s.loc m.q) b)))
  have hF (c : Color) (b : Bool) : 0 ≤ F c b := s.state.positive _
  apply lt_of_le_of_lt _ hs
  calc
    _ ≤ ∑ b, F m.c b := Finset.single_le_sum (f := F m.c) (fun b _ => hF _ b)
      (Finset.mem_univ m.b)
    _ ≤ ∑ c, ∑ b, F c b := Finset.single_le_sum (f := fun c => ∑ b, F c b)
      (fun c _ => Finset.sum_nonneg fun b _ => hF c b) (Finset.mem_univ m.c)
    _ ≤ _ := by
      unfold chargeAt
      apply le_add_of_nonneg_left
      split_ifs <;> norm_num

lemma omit_right (m : Letter) (A : Ops) (h : ∀ s, ‖A s‖ ≤ 1) :
    Tendsto (fun s : Scene => s.state.ev (A s * s.annih m)) cold (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he := (vanish m).sqrt
  rw [Real.sqrt_zero] at he
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) he
  exact (s.state.right_bound _ _).trans ((mul_le_mul_of_nonneg_right (h s)
    (Real.sqrt_nonneg _)).trans_eq (one_mul _))

lemma omit_left (m : Letter) (A : Ops) (h : ∀ s, ‖A s‖ ≤ 1) :
    Tendsto (fun s : Scene => s.state.ev ((s.annih m)ᴴ * A s)) cold (𝓝 0) := by
  have he := omit_right m (fun s => (A s)ᴴ) (by
    intro s; rw [Matrix.l2_opNorm_conjTranspose]; exact h s)
  have hc := (continuous_star.tendsto _).comp he
  simp only [Function.comp_def,star_zero,Complex.star_def,← Ensemble.adj,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hc
  exact hc

@[simp] lemma nil (s : Scene) : s.valOp [] = 1 := rfl
@[simp] lemma cons (s : Scene) (m : Letter) (l : List Letter) :
    s.valOp (m::l) = s.majorOp m * s.valOp l := rfl
lemma append (s : Scene) (a b : List Letter) :
    s.valOp (a++b) = s.valOp a * s.valOp b := by simp [valOp]
lemma val_norm (s : Scene) (l : List Letter) : ‖s.valOp l‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [cons]
    apply (norm_mul_le _ _).trans
    rw [majorOp,Wire.χnorm,one_mul]
    exact ih

lemma exchange (s : Scene) (m n : Letter) :
    s.annih m * s.majorOp n =
      (if m.c = n.c then pair m n s • (1:Op (Row s.len)) else 0) +
        signB (decide (m.c = n.c)) • (s.majorOp n * s.annih m) := by
  by_cases h : m.c = n.c
  · have he := (strand s.len n.c).front_anti (s.ix m) (s.ix n)
    unfold anti at he
    simp only [h,ite_true,decide_true,signB,neg_one_smul,annih,majorOp,pair]
    exact eq_add_neg_of_add_eq he
  · have hs (c : Color) (i : Major s.len) :
        slot c ((chain s.len).front i) = (strand s.len c).front i := by
      simp only [Wire.front,map_sum,map_smul,slot_ann]
    simp [h,signB,annih,majorOp,← hs,← slot_chi]
    exact slot_comm h _ _
end Scene

end Thermal
