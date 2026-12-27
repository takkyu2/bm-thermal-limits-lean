module

public import Thermal.Hold
public import Thermal.Law

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {L : ℕ} [NeZero L]
def activeRow (μ : ℝ) (a : Cuts L) := table (ringH μ a) (ringP a)

lemma held_mix (μ β : ℝ) (a : Cuts L) (f : ℝ → ℝ) :
    let F := Table.mix fun b => held μ (combine a b)
    let G := Table.mix fun _ : Row L => activeRow μ a
    Z β F.E = Z β G.E ∧ F.opt β f = G.opt β f := by
  have h := table_move (herm_mix (fun _ : Row L => ringH_herm μ a))
    (Matrix.blockDiagonal fun _ : Row L => ringP a) (exch a) β f
  dsimp only at h
  rw [exch_H,exch_P] at h
  have h1 := table_mix (fun b => held_herm μ (combine a b)) (fun b => heldP (combine a b)) β f
  have h2 := table_mix (fun _ : Row L => ringH_herm μ a) (fun _ => ringP a) β f
  exact ⟨h1.1.symm.trans (h.1.trans h2.1),h1.2.symm.trans (h.2.trans h2.2)⟩

lemma mix_mass {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] (Y : κ → Table ι) (β : ℝ) (f : ℝ → ℝ) :
    Z β (Table.mix Y).E * (Table.mix Y).opt β f =
      ∑ k, Z β (Y k).E * (Y k).opt β f := by
  have hz := Z_pos β (Table.mix Y).E
  rw [Table.mix_partition] at hz
  rw [Table.mix_partition,Table.mix_opt,mul_div_cancel₀ _ hz.ne']

omit [NeZero L] in
lemma label_sum (F : Label L → ℝ) :
    ∑ z, F z = ∑ a, ∑ b, F (combine a b) := by
  let e : Cuts L × Row L ≃ Label L :=
    ⟨fun y => combine y.1 y.2, fun z => (bad z,fun i => (z i).2),fun _ => rfl,fun _ => rfl⟩
  rw [← e.sum_comp F,Fintype.sum_prod_type]
  rfl

def labelW (μ β : ℝ) (z : Label L) := Z β (held μ z).E
lemma labelW_pos (μ β : ℝ) (z : Label L) : 0 < labelW μ β z := Z_pos _ _
def distM (μ β : ℝ) (L : ℕ) [NeZero L] : Law (Label L) :=
  Law.ofWeights (labelW μ β) (labelW_pos μ β)

lemma label_part (μ β : ℝ) (a : Cuts L) :
    ∑ b, labelW μ β (combine a b) = Fintype.card (Row L) * Z β (activeRow μ a).E := by
  have h := (held_mix μ β a 1).1
  simpa only [labelW,Table.mix_partition,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

lemma label_opt (μ β : ℝ) (a : Cuts L) (f : ℝ → ℝ) :
    ∑ b, labelW μ β (combine a b) * (held μ (combine a b)).opt β f =
      Fintype.card (Row L) * (Z β (activeRow μ a).E * (activeRow μ a).opt β f) := by
  have h := held_mix μ β a f
  unfold labelW
  rw [← mix_mass,h.1,h.2,mix_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

lemma row_avg (μ β : ℝ) (f : ℝ → ℝ) :
    (rowM μ L).opt β f = (distM μ β L).avg fun z => (held μ z).opt β f := by
  rw [distM,Law.ratio,label_sum,label_sum]
  simp only [label_part,label_opt,← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by positivity : (Fintype.card (Row L) : ℝ) ≠ 0),rowM,Table.mix_opt]
  rfl

lemma optical_avg (μ : ℝ) {β : ℝ} (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s =
      (distM μ β (n+3)).avg (fun z => (held μ z).opt β (s.indicator 1)) / ((n+3 : ℕ) : ℝ) := by
  rw [per_row μ hb, row_avg]

end Thermal
