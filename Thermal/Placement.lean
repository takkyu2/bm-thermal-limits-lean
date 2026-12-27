module

public import Thermal.SoftCut

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L M : ℕ} [NeZero L]

abbrev LevelPair := Σ _ : ℕ, Colored × Colored
def paired (M : ℕ) : Finset LevelPair :=
  (Finset.range (M+1)).sigma (fun n => level n ×ˢ level n)

lemma paired_iff {z : LevelPair} :
    z ∈ paired M ↔ z.1 ≤ M ∧ z.2.1 ∈ level z.1 ∧ z.2.2 ∈ level z.1 := by
  simp [paired]

def placement (L : ℕ) [NeZero L] (z : LevelPair) := joined L z.2.1 z.2.2
def coordinates (T : QuadSet L) : LevelPair := ⟨degree (west T),west T,east T⟩

lemma short_cut (h : L = 8*M) {n : ℕ} (hn : n ≤ M) : 2*n < L := by
  have := NeZero.ne L
  omega

lemma placement_spec (h : L = 8*M) {z : LevelPair} (hz : z ∈ paired M) :
    placement L z ∈ bareModes L ∧ wind (placement L z) = 1 ∧
    coordinates (placement L z) = z := by
  obtain ⟨hn,hp,hq⟩ := paired_iff.mp hz
  have hl := level_short hp (short_cut h hn)
  have hr := level_short hq (short_cut h hn)
  refine ⟨joined_bare hl hr,?_,?_⟩
  · rw [placement,joined_wind hl hr,(level_iff.mp hp).2,(level_iff.mp hq).2,sub_self,mul_zero,ωzero]
  rw [coordinates,placement,joined_west hl hr,joined_east hl hr,(level_iff.mp hp).2]

lemma placement_sub (h : L = 8*M) : (paired M).image (placement L) ⊆ bareModes L := by
  intro T ht
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
  exact (placement_spec h hz).1

lemma placement_inj (h : L = 8*M) : InjOn (placement L) (paired M:Set LevelPair) := by
  intro x hx y hy he
  have hh := congrArg coordinates he
  rwa [(placement_spec h hx).2.2,(placement_spec h hy).2.2] at hh

lemma placement_cover (h : L = 8*M) {T : QuadSet L}
    (ht : T ∈ bareModes L) (hl : omegaR T < 1) (hw : wind T = 1) :
    T ∈ (paired M).image (placement L) := by
  obtain ⟨hp,hq,he⟩ := light_unfold ht hl
  have hb := joined_lower hp hq (by rwa [he])
  have hd := light_equal hp hq (by rwa [he]) (by rwa [he])
  refine Finset.mem_image.mpr ⟨coordinates T,paired_iff.mpr ?_,he⟩
  exact ⟨show degree (west T) ≤ M by omega,level_iff.mpr ⟨hp.legal,rfl⟩,
    level_iff.mpr ⟨hq.legal,hd.symm⟩⟩

def contribution (L : ℕ) [NeZero L] (f : ℝ → ℝ) (p q : Colored) :=
  let S := joined L p q
  Real.pi/4 * L * omegaR S * f (omegaR S) * ∏ c, probabilityR (S c)

lemma paired_integral (h : L = 8*M) {f : ℝ → ℝ} (hf : ∀ x, 1 ≤ x → f x = 0) :
    (∫ x, f x ∂(vacLight L:Measure ℝ)) =
    ∑ n ∈ Finset.range (M+1), ∑ p ∈ level n, ∑ q ∈ level n, contribution L f p q := by
  rw [bare_integral,← Finset.sum_subset (placement_sub h),Finset.sum_image (placement_inj h)]
  · rw [paired,Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    have hz : (⟨n,p,q⟩:LevelPair) ∈ paired M :=
      paired_iff.mpr ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hn),hp,hq⟩
    rw [selected,ite_eq_left (placement_spec h hz).2.1]
    rfl
  intro T ht hv
  rw [selected]
  split
  · rename_i hw
    have hg : 1 ≤ omegaR T := le_of_not_gt (fun hl => hv (placement_cover h ht hl hw))
    rw [hf _ hg,mul_zero,zero_mul]
  rw [zero_mul]

def block (L : ℕ) [NeZero L] (f : ℝ → ℝ) (n : ℕ) :=
  ∑ p ∈ level n, ∑ q ∈ level n, contribution L f p q

lemma block_zero (L : ℕ) [NeZero L] (f : ℝ → ℝ) :
    block L f 0 = Real.pi/4 * baseFactor L * dGap L * f (dGap L) := by
  have hs : lightParts L emptyColor := by simp [lightParts,Short,emptyColor]
  have he : omegaR (joined L emptyColor emptyColor) = dGap L := by
    rw [joined_energy hs hs]
    simp [sideEnergy,partEnergy,emptyColor]
  have hp (c : Color) : probabilityR (joined L emptyColor emptyColor c) = baseP L := by
    simp [joined,joinModes,emptyColor,baseP]
  rw [block,level_zero,Finset.sum_singleton,Finset.sum_singleton,
    show baseFactor L = L*(baseP L)^4 from (base_scale L).symm]
  simp only [contribution,he,hp,Finset.prod_const,Finset.card_univ,Color,Fintype.card_fin]
  ring

end Thermal
