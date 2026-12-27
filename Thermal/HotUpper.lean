module

public import Thermal.Stage

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {L l : ℕ} [NeZero L] {μ β : ℝ}

lemma Table.ind_nn {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Table ι) (hb : 0 < β) (s : Set ℝ) : 0 ≤ A.opt β (s.indicator 1) := by
  rw [← A.light_mass hb]
  exact mass_nn _ _

lemma each_nn (μ : ℝ) (hb : 0 < β) (s : Set ℝ) (l : ℕ) (i : Fin L) (z : Label L) :
    0 ≤ eachOpt μ β (s.indicator 1) z l i := mul_nonneg (yes_nn _) (Table.ind_nn _ hb _)

set_option maxHeartbeats 600000 in
lemma each_upper (hμ : InWindow μ) (hb : 0 < β) (s : Set ℝ) (hl : l < L) (i : Fin L) :
    (distM μ β L).avg (fun z => eachOpt μ β (s.indicator 1) z l i) ≤ mass (stageM μ β l) s := by
  let b (e : Ends) := (fragment μ e.1 e.2 l).opt β (s.indicator 1)
  have hn (e : Ends) : 0 ≤ b e := Table.ind_nn _ hb _
  rw [stage_mass μ hb]
  have hq := no_defect hμ hb (segmentSites i l)
  rw [card_arc i hl] at hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (Finset.sum_nonneg fun e _ => hn e))
  rw [← Law.mul']
  apply Law.mono
  intro z
  let e : Ends := (wallLeft z i,wallRight z i l)
  change yes (Run z i l) * b e ≤ yes (clear z (segmentSites i l)) * ∑ e, b e
  exact mul_le_mul (yes_mono (fun h : Run z i l => h.clear_arc))
    (Finset.single_le_sum (f := b) (fun e _ => hn e)
      (Finset.mem_univ e)) (hn e) (yes_nn _)

def residueM (β : ℝ) (L : ℕ) := decayM β ^ L * envelope β L

lemma residue_nn (hb : 0 < β) (L : ℕ) : 0 ≤ residueM β L :=
  mul_nonneg (pow_nonneg (decay_nonneg hb) _) (envelope_nn hb _)

lemma residue_sum (hb : 0 < β) : Summable (residueM β) := by
  have ht := summable_pow_mul_geometric_of_norm_lt_one 4 (r := decayM β)
    (by rw [Real.norm_eq_abs,abs_of_nonneg (decay_nonneg hb)]; exact decay_lt _)
  refine (ht.mul_left (72^2 * Real.pi * β)).congr fun n => ?_
  unfold residueM envelope
  ring

lemma ring_upper (hμ : InWindow μ) (hb : 0 < β) (s : Set ℝ) :
    (distM μ β L).avg (fun z => ringOpt μ β (s.indicator 1) z) ≤ residueM β L := by
  have hq := no_defect hμ hb (Finset.univ : Finset (Fin L))
  rw [Finset.card_univ,Fintype.card_fin] at hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (envelope_nn hb _))
  rw [← Law.mul']
  apply Law.mono
  intro z
  apply mul_le_mul_of_nonneg_left _ (yes_nn _)
  refine le_trans ?_ (held_bound hμ hb z).2
  apply Table.mono _ hb
  intro i j _
  by_cases he : (held μ z).E i - (held μ z).E j ∈ s <;> simp [he]

lemma row_upper (hμ : InWindow μ) (hb : 0 < β) (s : Set ℝ) :
    (rowM μ L).opt β (s.indicator 1) ≤ residueM β L + L * (capM μ β).real s := by
  rw [row_avg]
  simp_rw [split_opt μ β (s.indicator 1)]
  rw [Law.add,Law.sum]
  refine add_le_add (ring_upper hμ hb s) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_partial hμ hb s L) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [Law.sum]
  apply (Finset.sum_le_sum fun i _ => each_upper hμ hb s (Finset.mem_range.mp hl) i).trans
  simp

lemma volume_upper (hμ : InWindow μ) (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s ≤ (capM μ β).real s + residueM β (n+3) := by
  rw [per_row μ hb,div_le_iff₀ (by positivity)]
  refine (row_upper hμ hb s).trans ?_
  have h : 1 ≤ ((n+3:ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n+3)
  nlinarith [mul_le_mul_of_nonneg_left h (residue_nn hb (n+3))]

end Thermal
