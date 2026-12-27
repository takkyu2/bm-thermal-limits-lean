module

public import Thermal.Statement
public import Thermal.AlmostEvery

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {μ β : ℝ} {ν : Spectrum}

lemma hot_result (hμ : InWindow μ) (hb : 0 < β) (hv : Bulk (opticalM μ β) ν) :
    Hot (lights μ) ν := by
  obtain ⟨hs,hx⟩ := thermal_support hμ hb hv
  have h := thermal_inverse hμ hb hv
  exact ⟨hs,fun x he => ⟨hx x he,atom_pole (hx x he)⟩,thermal_drude hμ hb hv,h,
    inverse_little h,inverse_band h,thermal_ae hμ hb hv⟩

lemma selections (hμ : InWindow μ) : ∃ u, ThermalSelection μ u := by
  have h (β : ℝ) : ∃ ν, 0 < β → Bulk (opticalM μ β) ν := by
    by_cases hb : 0 < β
    · obtain ⟨ν,hv⟩ := exists_hot hμ hb
      exact ⟨ν,fun _ => hv⟩
    · exact ⟨0,fun h => (hb h).elim⟩
  exact Classical.axiomOfChoice h

lemma hot_no_point {C : Set ℝ} {δ : ℝ} (hd : 0 < δ) (hc : DenseLines C δ)
    (h : Hot C ν) (v : ℝ) : ¬PointDC ν v := by
  apply Accumulating.no_point _ v
  intro t ht
  have hm := lt_min ht hd
  obtain ⟨x,hx,he⟩ := hc _ _ (half_pos hm) (half_lt_self hm) (min_le_right _ _)
  exact ⟨x,⟨(half_pos hm).trans hx.1,hx.2.trans_le (min_le_left _ _)⟩,h.2.1 x he⟩

lemma no_III (hμ : InWindow μ) {δ : ℝ} (hd : 0 < δ) (hc : DenseLines (lights μ) δ)
    (v : ℝ) : ¬ PointIII μ v := by
  rintro ⟨u,p,hu,hp,_⟩
  obtain ⟨β,hb,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and hp).exists
  exact hot_no_point hd hc (hot_result hμ hb (hu β hb)) (p β) ht

lemma FullIII.weak {v : ℝ} (h : FullIII μ v) : PointIII μ v := by
  obtain ⟨u,p,hu,hp,hv⟩ := h
  exact ⟨u,p,fun β hb => (hu β hb).mapClusterPt,hp,hv⟩

end Thermal
