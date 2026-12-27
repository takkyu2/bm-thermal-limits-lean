module

public import Thermal.Ends

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L] {s t : Parts} {i : ℕ}

lemma right_ram (h : Short L s) (hi : i ∈ s) : ram (rightK L i) = (i:ℝ) := by
  rw [ram,right_val h hi]
lemma left_ram (h : Short L s) (hi : i ∈ s) : ram (leftK L i) = (L:ℝ)-i := by
  rw [ram,left_val h hi,Nat.cast_sub (by have := h i hi;omega)]

lemma join_scalar (hs : Short L s) (ht : Short L t) (f : ℝ → ℝ) :
    ∑ i ∈ joinModes L s t, f (ram i) =
    (∑ i ∈ s, f i) + ∑ i ∈ t, f (L-i:ℝ) := by
  rw [join_sum hs ht]
  exact congrArg₂ (·+·) (Finset.sum_congr rfl fun i hi => by rw [right_ram hs hi])
    (Finset.sum_congr rfl fun i hi => by rw [left_ram ht hi])

lemma prod_omega {α : Type} (L : ℕ) (s : Finset α) (f : α → ℝ) :
    ∏ i ∈ s, ω L (f i) = ω L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,ωadd]

lemma join_momentum (hs : Short L s) (ht : Short L t) :
    spinMomentum (joinModes L s t) = ω L (2*((partSize s:ℝ)-partSize t)) := by
  rw [spinMomentum,joinModes,Finset.prod_union (disjoint_ends hs ht),
    Finset.prod_image (right_inj hs),Finset.prod_image (left_inj ht)]

  have hh (i : ℕ) (hi : i ∈ s) : ω L (ram (rightK L i)) ^ 2 = ω L (2*i) := by
    rw [right_ram hs hi,ωpow,Nat.cast_ofNat]
  have hl (i : ℕ) (hi : i ∈ t) : ω L (ram (leftK L i)) ^ 2 = ω L (-(2*i:ℝ)) := by
    rw [left_ram ht hi,ωsub,ωend,mul_pow,← map_pow,ωpow,Nat.cast_ofNat,ωneg]
    norm_num
  rw [Finset.prod_congr rfl hh,Finset.prod_congr rfl hl,prod_omega,prod_omega,← ωadd,
    Finset.sum_neg_distrib,← Finset.mul_sum,← Finset.mul_sum,partSize,partSize,
    Nat.cast_sum,Nat.cast_sum]
  congr 1
  ring

def joined (L : ℕ) [NeZero L] (p q : Colored) : QuadSet L := fun c => joinModes L (p c) (q c)
def west (T : QuadSet L) : Colored := fun c => firstEnd (T c)
def east (T : QuadSet L) : Colored := fun c => lastEnd (T c)
def lightParts (L : ℕ) (p : Colored) := ∀ c, Short L (p c)

variable {p q : Colored} {n : ℕ}
omit [NeZero L] in
lemma lightParts.legal (h : lightParts L p) : legal p := fun c => (h c).proper

omit [NeZero L] in
lemma level_short (hp : p ∈ level n) (hn : 2*n < L) : lightParts L p := by
  obtain ⟨h,hp⟩ := level_iff.mp hp
  exact fun c i hi => ⟨(h c).pos hi,by have := member_le hi;omega⟩

lemma joined_west (hp : lightParts L p) (hq : lightParts L q) : west (joined L p q) = p :=
  funext fun c => first_join (hp c) (hq c)
lemma joined_east (hp : lightParts L p) (hq : lightParts L q) : east (joined L p q) = q :=
  funext fun c => last_join (hp c) (hq c)
lemma joined_bare (hp : lightParts L p) (hq : lightParts L q) : joined L p q ∈ bareModes L :=
  bare_iff.mpr fun c h => (join_valid (hp c) (hq c) 0 h).1 rfl

lemma joined_wind (hp : lightParts L p) (hq : lightParts L q) :
    wind (joined L p q) = ω L (2*((degree p:ℝ)-degree q)) := by
  simp only [wind,joined]
  rw [Finset.prod_congr rfl (fun c _ => join_momentum (hp c) (hq c)),prod_omega,
    ← Finset.mul_sum,Finset.sum_sub_distrib,degree,degree,Nat.cast_sum,Nat.cast_sum]

def dGap (L : ℕ) := 8 * Real.tan (arc L/2)
def partEnergy (L : ℕ) (s : Parts) := ∑ i ∈ s, Wire.disp L i
def sideEnergy (L : ℕ) (p : Colored) := ∑ c, partEnergy L (p c)

lemma dGap_pos (L : ℕ) [NeZero L] : 0 < dGap L :=
  mul_pos (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two
    (half_pos (arc_pos L)) (by linarith [arc_le L,Real.pi_pos]))

lemma joined_energy (hp : lightParts L p) (hq : lightParts L q) :
    omegaR (joined L p q) = dGap L + (sideEnergy L p + sideEnergy L q) := by
  have he (c : Color) :
      gapR L (joinModes L (p c) (q c)) =
        2*Real.tan (arc L/2) + (partEnergy L (p c) + partEnergy L (q c)) := by
    rw [gap_eq,join_scalar (hp c) (hq c) (Wire.disp L)]
    simp only [disp_rev,partEnergy]
  simp only [omegaR,joined,he,Finset.sum_add_distrib,sideEnergy,Finset.sum_const,
    Finset.card_univ,dGap,nsmul_eq_mul,Color,Fintype.card_fin,Nat.cast_ofNat]
  ring

end Thermal
