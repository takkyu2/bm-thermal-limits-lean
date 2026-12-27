module

public import Thermal.Ket
public import Thermal.Phase

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [Nonempty ι] {β : ℝ}

def boltz (β : ℝ) (E : ι → ℝ) := Law.ofWeights (fun i => Real.exp (-β*E i))
    fun _ => Real.exp_pos _

lemma boltz_ratio (β : ℝ) (E f : ι → ℝ) :
    (boltz β E).avg f = (∑ i, Real.exp (-β*E i) * f i) / Z β E :=
  Law.ratio _ _ _

lemma boltz_exponential (β : ℝ) (E : ι → ℝ) :
    Real.exp (β*(boltz β E).avg E) ≤ Fintype.card ι / Z β E := by
  have h := convexOn_exp.map_sum_le (w := (boltz β E).w)
    (p := fun i => β*E i) (fun i _ => (boltz β E).good i)
    (boltz β E).total (fun _ _ => mem_univ _)
  simp only [smul_eq_mul] at h
  have hh : ∑ i, (boltz β E).w i * (β * E i) = β * (boltz β E).avg E :=
    (boltz β E).mul _ _
  rw [hh] at h
  refine h.trans_eq ?_
  rw [← Law.avg,boltz_ratio]
  simp [← Real.exp_add]

lemma boltz_entropy (hβ : 0 < β) (E : ι → ℝ) (i : ι) :
    (boltz β E).avg E ≤ E i + Real.log (Fintype.card ι) / β := by
  have hc : (0:ℝ) < Fintype.card ι := by positivity
  have hZ : Real.exp (-β*E i) ≤ Z β E :=
    Finset.single_le_sum (f := fun j => Real.exp (-β*E j))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have he := (boltz_exponential β E).trans
    (div_le_div_of_nonneg_left hc.le (Real.exp_pos _) hZ)
  rw [le_div_iff₀ (Real.exp_pos _),← Real.exp_add] at he
  have hh := Real.exp_le_exp.mp (he.trans_eq (Real.exp_log hc).symm)
  rw [← sub_le_iff_le_add',le_div_iff₀ hβ]
  linarith

variable {L : ℕ} [NeZero L]
abbrev StateM (L : ℕ) := Row L × Cuts L
def clearRow (L : ℕ) : Cuts L := fun _ => false
def traceM (μ β : ℝ) (L : ℕ) [NeZero L] := boltz β (rowM μ L).E
def eigenM (μ : ℝ) (x : StateM L) := eigen (ringH_herm μ x.2) x.1

lemma eigenM_energy (μ : ℝ) (x : StateM L) :
    (eigenM μ x).obs (ringH μ x.2) = (rowM μ L).E x := eigen_val _ _

omit [NeZero L] in
lemma row_card (L : ℕ) : Fintype.card (StateM L) = 32^L := by
  simp [StateM,Row,Spin,Color,Cuts,← mul_pow]

lemma row_entropy (μ : ℝ) (hb : 0 < β) (ρ : Ensemble (Row L)) :
    (traceM μ β L).avg (fun x => (eigenM μ x).obs (ringH μ x.2)) ≤
      ρ.obs (ringH μ (clearRow L)) + (L:ℝ) * Real.log 32 / β := by
  let a := clearRow L
  let π := (ρ.inFrame _ (frame_modes (ringH_herm μ a)).right).law
  let E := (modes (ringH μ a)).1
  have hh (i : Row L) := boltz_entropy hb (rowM μ L).E (i,a)
  have he : Fintype.card (Row L × Cuts L) = 32^L := row_card _
  simp only [he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  rw [ρ.energy_law (ringH_herm μ (clearRow L))]
  simp only [eigenM_energy]
  have h := π.mono (f := fun _ => (traceM μ β L).avg (rowM μ L).E)
    (g := fun i => E i + L * Real.log 32 / β) hh
  rw [Law.const,Law.add,Law.const] at h
  exact h

end Thermal
