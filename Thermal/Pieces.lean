module

public import Thermal.Readout

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {L : ℕ} [NeZero L] {z : Label L}

lemma scan_sum (μ β : ℝ) (f : ℝ → ℝ) (r : Finset (Fin L × ℕ)) (hr : r ⊆ runs z)
    (s : Finset (Fin L)) (hs : ∀ b ∈ r, segmentSites b.1 b.2 ⊆ s)
    (hc : ∀ j ∈ s, bad z j = false → ∃ b ∈ r, j ∈ segmentSites b.1 b.2) :
    scan μ β f z s = ∑ b ∈ r, sectionOpt μ β f z b.1 b.2 := by
  induction r using Finset.induction_on generalizing s with
  | empty =>
    rw [Finset.sum_empty]
    refine scan_end μ β f z s fun j hj => ?_
    cases h : bad z j
    · simpa using hc j hj h
    · rfl
  | @insert a r ha ih =>
    have h := mem_runs.mp (hr (Finset.mem_insert_self a r))
    have h' : r ⊆ runs z := (Finset.subset_insert _ _).trans hr
    rw [h.remove μ β f s (hs a (Finset.mem_insert_self _ _)),Finset.sum_insert ha]
    congr 1
    apply ih h'
    · intro b hb j hj
      refine Finset.mem_sdiff.mpr ⟨hs b (Finset.mem_insert_of_mem hb) hj,fun he => ?_⟩
      have eq : a = b := h.unique (mem_runs.mp (h' hb)) he hj
      exact ha (eq.symm ▸ hb)
    · intro j hj hg
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨b,hb,h3⟩ := hc j h1 hg
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact (h2 h3).elim
      · exact ⟨b,hb,h3⟩

lemma pieces (μ β : ℝ) (f : ℝ → ℝ) (h : ¬clear z Finset.univ) :
    (held μ z).opt β f = ∑ b ∈ runs z, sectionOpt μ β f z b.1 b.2 := by
  rw [← scan_full]
  refine scan_sum _ _ _ _ (Finset.Subset.refl _) _ (fun _ _ => Finset.subset_univ _) ?_
  intro j _ hg
  obtain ⟨i,l,h0,hj⟩ := has_run h j hg
  exact ⟨(i,l),mem_runs.mpr h0,hj⟩

def ringOpt (μ β : ℝ) (f : ℝ → ℝ) (z : Label L) :=
  yes (clear z Finset.univ) * (held μ z).opt β f

def eachOpt (μ β : ℝ) (f : ℝ → ℝ) (z : Label L) (l : ℕ) (i : Fin L) :=
  yes (Run z i l) * sectionOpt μ β f z i l

lemma split_opt (μ β : ℝ) (f : ℝ → ℝ) (z : Label L) :
    (held μ z).opt β f = ringOpt μ β f z +
      ∑ l ∈ Finset.range L, ∑ i, eachOpt μ β f z l i := by
  by_cases h : clear z Finset.univ
  · have hh (i : Fin L) (l : ℕ) : ¬Run z i l := fun g => by
      have he := g.left
      rw [h i (Finset.mem_univ _)] at he
      contradiction
    simp [ringOpt,h,eachOpt,hh]
  · rw [pieces μ β f h,ringOpt,yes_neg h,zero_mul,zero_add,runs,Finset.sum_filter,
      Finset.sum_product,Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hr : Run z i l <;> simp [eachOpt,hr]

end Thermal
