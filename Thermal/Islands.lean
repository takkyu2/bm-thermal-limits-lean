module

public import Thermal.Poisson
public import Thermal.Grid
public import Thermal.Copies
public import Thermal.Tight

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  [Fintype A] [Nonempty A] {r : ℕ} (M : Plane A Q r)
  {β : ℝ} (hβ : 0 < β)

include hβ in
lemma bulk_exists : ∃ ν, Bulk (boxes M β) ν :=
  tight_bulk _ (Real.pi / 2 * (r:ℝ)^4) (Real.pi / 2 * (8*(r:ℝ)^8)) (by positivity)
    (fun L => (M (L,L)).mass_bound hβ) (fun L _ => (M (L,L)).tail hβ)

include hβ in
lemma line_lower (h : Islands M) {x : ℝ} (hx : x ∈ active M β) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ L in atTop, b ≤ mass (boxes M β L) {x} := by
  classical
  obtain ⟨_,d,τ,ho⟩ := hx
  obtain ⟨p,e,w,_,hs⟩ := h d τ
  let B := (M d).block τ
  let c := cost A (Cells (p,p)) r β
  have hc : 0 < c := cost_pos β
  let D := (2*((p:ℝ)+1))^2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨B.opt β 1 (point x) / (D*c),div_pos ho (mul_pos hd hc),?_⟩
  filter_upwards [eventually_ge_atTop p] with L hL
  rw [boxes,LocalBox.spectrum_atom _ _ hβ]
  have hp := packed (M (L,L)) B (fun i : Grid p L => e.trans (packedAt i))
    packedAt w (fun _ _ hij a b => packed_disjoint hij (e a) (e b))
    (fun σ i => hs L _ (packed_translate i) σ) β hβ _ (point_nonneg x)
  apply le_trans _ hp
  have ha : 0 < (Fintype.card (Cells (L,L)) : ℝ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hd hc) (mul_pos ha hc)]
  convert mul_le_mul_of_nonneg_left (packed_area hL) (mul_pos ho hc).le using 1 <;>
    dsimp [D,c,B] <;> ring

include hβ in
lemma line_atom {ν : Spectrum} (h : Islands M) (hν : Bulk (boxes M β) ν)
    {x : ℝ} (hx : x ∈ active M β) : 0 < mass ν {x} := by
  obtain ⟨b,hb,hh⟩ := line_lower M hβ h hx
  exact hb.trans_le (hν.lower_closed isClosed_singleton hh)

lemma raw_witness {ι : Type} [Fintype ι] (E : ι → ℝ) (J : Op ι)
    {β : ℝ} (hb : 0 < β) (i j : ι) :
    coeff β 1 (E j) (E i) * ‖J i j‖^2 ≤ raw β E J (point (E i - E j)) := by
  let w a b := coeff β (point (E i-E j)) (E b) (E a) * ‖J a b‖^2
  have hn (a b) : 0 ≤ w a b :=
    mul_nonneg (coeff_nonneg hb (point_nonneg _) _ _) (sq_nonneg _)
  have eq : coeff β 1 (E j) (E i) * ‖J i j‖^2 = w i j := by
    simp [w,coeff,point]
  rw [eq]
  exact le_trans (Finset.single_le_sum (f := w i) (fun b _ => hn i b) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun a => ∑ b, w a b)
      (fun a _ => Finset.sum_nonneg (fun b _ => hn a b)) (Finset.mem_univ i))

include hβ in
lemma finite_avoids {s : Set ℝ} (hs : ∀ x ∈ s, x ∉ active M β) (L : ℕ) :
    mass (boxes M β L) s = 0 := by
  rw [boxes, LocalBox.spectrum_val _ _ hβ, LocalBox.avg_raw]
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun j _ => ?_
  let P := (M (L,L)).block τ
  let x := P.E i - P.E j
  change coeff β (s.indicator 1) (P.E j) (P.E i) * ‖P.J 1 i j‖^2 = 0
  by_cases h : P.E j < P.E i
  · by_cases hx : x ∈ s
    · have hw := raw_witness P.E (P.J 1) hβ i j
      have hz : P.opt β 1 (point x) ≤ 0 :=
        le_of_not_gt (fun hv => hs x hx ⟨sub_pos.mpr h, (L,L), τ, hv⟩)
      have he : raw β P.E (P.J 1) (point x) ≤ 0 :=
        by simpa using (div_le_iff₀ (Z_pos β P.E)).mp hz
      have eq : coeff β (s.indicator 1) (P.E j) (P.E i) = coeff β 1 (P.E j) (P.E i) := by
        simp [coeff, show P.E i - P.E j ∈ s from hx]
      rw [eq]
      exact le_antisymm (hw.trans he)
        (mul_nonneg (coeff_nonneg hβ (f := 1) (fun _ => zero_le_one) _ _) (sq_nonneg _))
    · simp [coeff,h,show P.E i - P.E j ∉ s from hx]
  · simp [coeff,h]

include hβ in
lemma avoids {ν : Spectrum} (hν : Bulk (boxes M β) ν) {s : Set ℝ} (ho : IsOpen s)
    (hs : ∀ x ∈ s, x ∉ active M β) : mass ν s = 0 :=
  hν.zero_open ho (Eventually.of_forall (finite_avoids M hβ hs))

include hβ in
lemma supported {ν : Spectrum} (h : Islands M) (hν : Bulk (boxes M β) ν) :
    (ν : Measure ℝ).support = closure (active M β) := by
  apply Subset.antisymm
  · intro x hx
    by_contra ho
    have hv := avoids M hβ hν isClosed_closure.isOpen_compl
      (fun y hy hu => hy (subset_closure hu))
    have hp := (Measure.mem_support_iff_forall _).mp hx _ (isClosed_closure.isOpen_compl.mem_nhds ho)
    exact hp.ne' ((mass_zero_iff _ _).mp hv)
  · apply closure_minimal _ Measure.isClosed_support
    intro x hx
    rw [Measure.mem_support_iff_forall]
    intro s hs
    have hp := (line_atom M hβ h hν hx).trans_le
      (mass_mono ν (singleton_subset_iff.mpr (mem_of_mem_nhds hs)))
    exact pos_of_ne_zero fun hz => hp.ne' ((mass_zero_iff _ _).mpr hz)

include hβ in
lemma dichotomy {ν : Spectrum} (h : Islands M) (hν : Bulk (boxes M β) ν) :
    Gap ν ∨ Accumulating ν := by
  by_cases hg : Gap ν
  · exact Or.inl hg
  right
  intro δ hδ
  by_cases hex : ∃ x ∈ Ioo 0 δ, x ∈ active M β
  · obtain ⟨x,hx,hb⟩ := hex
    have hp := line_atom M hβ h hν hb
    exact ⟨x,hx,hp,atom_pole hp⟩
  · exact (hg ⟨δ,hδ,avoids M hβ hν isOpen_Ioo
      (fun x hx ha => hex ⟨x,hx,ha⟩)⟩).elim

include hβ in
lemma conclusion (h : Islands M) {ν : Spectrum} (hν : Bulk (boxes M β) ν) :
    IslandResult M β ν := by
  have hn : mass ν (Iio 0) = 0 :=
    avoids M hβ hν isOpen_Iio (fun _ hx hy => (not_lt.mpr hy.1.le) hx)
  have hd := dichotomy M hβ h hν
  exact ⟨fun _ => line_atom M hβ h hν, by rw [supported M hβ h hν], hd,
    fun _ => no_dc hn hd⟩

end Thermal
