module

public import Thermal.LocalOp

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma bundle_four (A : Color → OneOp L) :
    bundle A = slot 0 (A 0) * slot 1 (A 1) * slot 2 (A 2) * slot 3 (A 3) := by
  simp only [slot_eq,bundle_mul]
  congr 1
  funext i
  fin_cases i <;> norm_num

lemma order_link (i : Fin L) :
    orderOp i * orderOp (i+1) =
      (strand L 0).bond i * (strand L 1).bond i * (strand L 2).bond i * (strand L 3).bond i := by
  rw [orderOp,orderOp,bundle_mul,bundle_four]
  simp only [Wire.bond,slot_mul,slot_X]

omit [NeZero L] in
lemma order_comm (i j : Fin L) : orderOp i * orderOp j = orderOp j * orderOp i := by
  simp only [orderOp,bundle_mul]
  congr 1
  exact funext fun _ => (chain L).xc _ _

namespace Scene
def atO (q : ℤ) (s : Scene) := orderOp (s.loc q)

lemma couple (q : ℤ) : Local fun s => atO q s * atO (q+1) s := by
  apply ((((local_bond q 0).mul (local_bond q 1)).mul (local_bond q 2)).mul
    (local_bond q 3)).congr
  exact Eventually.of_forall fun s => by rw [atO,atO,loc_next,order_link]

lemma coupled (q : ℤ) : Local fun s => orderOp s.origin * atO q s := by
  induction q using Int.induction_on with
  | zero =>
    simpa [atO,order_sq] using Local.mk Poly.one
  | succ n ih =>
    apply (ih.mul (couple (n:ℤ))).congr
    refine Eventually.of_forall fun s => ?_
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (atO _ _)]
    simp [atO,order_sq]
  | pred n ih =>
    let m := -(n:ℤ)-1
    have hh : Local fun s => atO (-(n:ℤ)) s * atO m s := by
      apply (couple m).congr
      refine Eventually.of_forall fun s => ?_
      rw [show m+1 = -(n:ℤ) by unfold m; ring,atO,atO,order_comm]
    apply (ih.mul hh).congr
    refine Eventually.of_forall fun s => ?_
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (atO _ _)]
    simp [atO,order_sq,m,sub_eq_add_neg]

def hereGate (μ : ℝ) (p : ℤ) (s : Scene) := gate μ s.a s.twistEnd (s.loc p)
lemma turned (μ : ℝ) (p : ℤ) :
    Local fun s => orderOp s.origin * hereGate μ p s * orderOp s.origin := by
  by_cases h : p = 0
  · subst p
    apply ((local_gate μ 0).add ((local_drive 0).add (local_drive 0))).congr
    filter_upwards [clean 0] with s hs
    rw [loc_zero] at hs
    rw [hereGate,loc_zero,gate,hs.2]
    have he : orderOp s.origin * energy (hDiag μ s.a s.twistEnd s.origin) =
        energy (hDiag μ s.a s.twistEnd s.origin) * orderOp s.origin := by
      rw [← spin_good hs.2]
      exact (diag_pair_comm _ _).eq
    simp only [Bool.false_eq_true,ite_false,Matrix.mul_sub,Matrix.sub_mul,he,order_drive,
      Matrix.neg_mul,Matrix.mul_assoc,order_sq,Matrix.mul_one]
    abel
  · apply (local_gate μ p).congr
    filter_upwards [coord p,clean 0] with s hq hs
    rw [loc_zero] at hs
    have hk : s.loc p ≠ s.origin := by intro he; rw [he] at hq; omega
    rw [hereGate,Matrix.mul_assoc,← spin_good hs.2, (gate_spin hk).eq,
      ← Matrix.mul_assoc,spin_good hs.2,order_sq,Matrix.one_mul]

def adHere (μ : ℝ) (n : ℕ) (s : Scene) :=
  nest (rowHam μ s.a s.twistEnd) n (spinO s.a s.origin)

lemma neutral (μ : ℝ) (n : ℕ) :
    Local fun s => adHere μ n s * orderOp s.origin := by
  induction n with
  | zero =>
    apply (Local.mk Poly.one).congr
    filter_upwards [clean 0] with s hs
    rw [loc_zero] at hs
    rw [adHere,nest,spin_good hs.2,order_sq]
  | succ n ih =>
    let F (q : ℤ) (s : Scene) :=
      comm (hereGate μ q s) (adHere μ n s) * orderOp s.origin
    have hF (q : ℤ) : Local (F q) := by
      apply (((local_gate μ q).mul ih).sub (ih.mul (turned μ q))).congr
      refine Eventually.of_forall fun s => ?_
      unfold F hereGate comm
      rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc (adHere _ _ _),
        ← Matrix.mul_assoc (orderOp _),← Matrix.mul_assoc (orderOp _),order_sq,Matrix.one_mul,
        Matrix.mul_assoc]
    apply (Local.sum (radius (2*n+1)) F fun q _ => hF q).congr
    filter_upwards [offsets (2*n+1) (fun s i =>
      comm (gate μ s.a s.twistEnd i) (adHere μ n s))] with s h
    rw [adHere,nest_succ,(nest_reach _ _ _ _ _).expand]
    change _ = (∑ j ∈ around s.origin (2*n+1),
      comm (gate μ s.a s.twistEnd j) (adHere μ n s)) * _
    rw [h,Finset.sum_mul]
    rfl

lemma mixed (μ : ℝ) (n : ℕ) (q : ℤ) :
    Local (fun s => adHere μ n s * spinO s.a (s.loc q)) := by
  apply ((neutral μ n).mul (coupled q)).congr
  filter_upwards [clean q] with s hs
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (orderOp _),order_sq,Matrix.one_mul,spin_good hs.2]
  rfl

def sample (μ : ℝ) (n : ℕ) (s : Scene) :=
  s.state.obs (localMoment μ s.a s.twistEnd n s.origin)

lemma local_cold (μ : ℝ) (k : ℕ) : ∃ v, Tendsto (sample μ (2*k+1)) cold (𝓝 v) := by
  let n := 2*k+1
  let F (q : ℤ) (s : Scene) := adHere μ n s * spinO s.a (s.loc q)
  obtain ⟨z,hz⟩ := (Local.sum (radius (2*n)) F (fun q _ => mixed μ n q)).settles
  have h := (tendsto_const_nhds (x := (-2:ℝ))).mul ((Complex.continuous_re.tendsto z).comp hz)
  refine ⟨_,h.congr' ?_⟩
  filter_upwards [offsets (2*n) (fun s i => comm (spinO s.a i) (adHere μ n s))] with s he
  change -2 * s.state.obs (∑ q ∈ radius (2*n), F q s) = s.state.obs (localMoment μ s.a s.twistEnd n s.origin)
  unfold adHere at he
  rw [localMoment,(nest_reach _ _ _ _ _).contract,he,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (odd_obs _ (spin_herm _ _) (nest_adjoint (rowHam_star ..) (spin_herm _ _) k).2).symm
end Scene

end Thermal
