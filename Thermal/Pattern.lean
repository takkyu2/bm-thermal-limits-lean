module

public import Thermal.HotTight

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {μ β : ℝ} {L l : ℕ} [NeZero L]

def addr (i : Fin L) (h : l+2 ≤ L) : Fin (l+2) ↪ Fin L where
  toFun k := step i k.val
  inj' _ _ he := Fin.ext (run_step_inj i (by omega) (by omega) he)

lemma addr_apply (i : Fin L) (h : l+2 ≤ L) (k : Fin (l+2)) :
    addr i h k = step i k.val := rfl

lemma pattern (i : Fin L) (h : l+2 ≤ L) (hl : 0 < l) (a b : Spin) (z : Label L)
    (hz : z ∘ addr i h = fun k => pad a b (emptyRow l) k.val) :
    Run z i l ∧ wallLeft z i = a ∧ wallRight z i l = b := by
  have h0 : z i = (true,a) := by
    simpa [addr_apply,pad] using congrFun hz ⟨0,by omega⟩
  have he : z (step i (l+1)) = (true,b) := by
    simpa [addr_apply,pad] using congrFun hz ⟨l+1,by omega⟩
  refine ⟨⟨hl,by omega,by simp [bad,h0],by simp [bad,he],?_⟩,by simp [wallLeft,h0],
    by simp [wallRight,he]⟩
  intro k hk
  have hh := congrFun hz ⟨k+1,by omega⟩
  simpa [addr_apply,pad,hk,bad] using congrArg Prod.fst hh

lemma each_lower (hμ : InWindow μ) (hb : 0 < β) (s : Set ℝ) (hl : 0 < l) (h : l+2 ≤ L)
    (a b : Spin) (i : Fin L) :
    chance β (l+2) * (fragment μ a b l).opt β (s.indicator 1) ≤
      (distM μ β L).avg (fun z => eachOpt μ β (s.indicator 1) z l i) := by
  let w : Fin (l+2) → Bit := fun k => pad a b (emptyRow l) k.val
  have hp := patch_prob hμ hb (addr i h) w
  rw [Fintype.card_fin] at hp
  refine (mul_le_mul_of_nonneg_right hp (Table.ind_nn _ hb _)).trans ?_
  rw [← Law.mul']
  apply Law.mono
  intro z
  by_cases hz : z ∘ addr i h = w
  · obtain ⟨hg,h1,h2⟩ := pattern i h hl a b z hz
    simp only [eachOpt,yes_of hz,yes_of hg,sectionOpt,h1,h2,le_refl]
  · rw [yes_neg hz,zero_mul]
    exact each_nn _ hb _ _ _ _

lemma row_lower (hμ : InWindow μ) (hb : 0 < β) (s : Set ℝ) (hl : 0 < l) (h : l+2 ≤ L)
    (a b : Spin) :
    L * (chance β (l+2) * (fragment μ a b l).opt β (s.indicator 1)) ≤
      (rowM μ L).opt β (s.indicator 1) := by
  rw [row_avg]
  simp_rw [split_opt μ β (s.indicator 1)]
  rw [Law.add,Law.sum]
  refine le_add_of_nonneg_of_le (Law.pos _ (fun z => mul_nonneg (yes_nn _) (Table.ind_nn _ hb _))) ?_
  have hp (k : ℕ) : 0 ≤ (distM μ β L).avg (fun z => ∑ i, eachOpt μ β (s.indicator 1) z k i) :=
    Law.pos _ fun z => Finset.sum_nonneg fun i _ => each_nn μ hb s k i z
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_range.mpr (by omega : l < L)))
  rw [Law.sum]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => each_lower hμ hb s hl h a b i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using ht

lemma fragment_lower (hμ : InWindow μ) (hb : 0 < β) {ν : Spectrum}
    (hv : Bulk (opticalM μ β) ν) (hl : 0 < l) (a b : Spin) {s : Set ℝ} (hs : IsClosed s) :
    chance β (l+2) * (fragment μ a b l).opt β (s.indicator 1) ≤ mass ν s := by
  apply hv.lower_closed hs
  filter_upwards [eventually_ge_atTop l] with n hn
  rw [per_row μ hb,le_div_iff₀ (by positivity),mul_comm _ ((n+3:ℕ):ℝ)]
  exact row_lower hμ hb _ hl (by omega) a b

end Thermal
