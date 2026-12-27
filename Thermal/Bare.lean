module

public import Thermal.ShapeLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]
def bareModes (L : ℕ) [NeZero L] :=
  (Finset.univ : Finset (QuadSet L)).filter (fun T => ∀ c, 0 ∉ T c)
def stripZero (S : QuadSet L) : QuadSet L := fun c => (S c).erase 0

lemma bare_iff {T : QuadSet L} : T ∈ bareModes L ↔ ∀ c, 0 ∉ T c := by simp [bareModes]
lemma strip_bare (S : QuadSet L) : stripZero S ∈ bareModes L :=
  bare_iff.mpr fun _ => Finset.notMem_erase _ _

lemma gap_strip (S : Config L) : gapR L (S.erase 0) = gapR L S := by
  rw [gap_eq,gap_eq]
  by_cases h : 0 ∈ S
  · rw [← Finset.sum_erase_add S _ h]
    simp [Wire.disp,ram,angle]
  rw [Finset.erase_eq_of_notMem h]

lemma strip_energy (S : QuadSet L) : omegaR (stripZero S) = omegaR S := by
  simp only [omegaR,stripZero,gap_strip]

lemma spin_strip (S : Config L) : spinMomentum (S.erase 0) = spinMomentum S := by
  rw [spinMomentum,spinMomentum]
  by_cases h : 0 ∈ S
  · rw [← Finset.prod_erase_mul S _ h];simp [ram]
  rw [Finset.erase_eq_of_notMem h]

lemma strip_wind (S : QuadSet L) : wind (stripZero S) = wind S := by
  simp only [wind,stripZero,spin_strip]

lemma single_fiber (T : Config L) (ht : 0 ∉ T) :
    (∑ S : Config L, if S.erase 0 = T then siteRate S else 0) = probabilityR T := by
  let A := ({T,insert 0 T}:Finset (Config L))
  have ha : T ≠ insert 0 T := fun h => ht (h.symm ▸ (Finset.mem_insert_self _ _))
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · unfold A
    rw [Finset.sum_insert (by simp [ha]),Finset.sum_singleton,Finset.erase_eq_of_notMem ht,
      Finset.erase_insert ht,ite_eq_left rfl,ite_eq_left rfl,probabilityR]
  intro S _ h
  apply ite_eq_right
  intro he
  apply h
  by_cases hs : 0 ∈ S
  · have hh : insert 0 T = S := by rw [← he,Finset.insert_erase hs]
    simp [A,hh]
  rw [Finset.erase_eq_of_notMem hs] at he
  simp [A,he]

lemma quad_fiber (T : QuadSet L) (ht : T ∈ bareModes L) :
    (∑ S : QuadSet L, if stripZero S = T then ∏ c, siteRate (S c) else 0) =
      ∏ c, probabilityR (T c) := by
  have he (c : Color) := single_fiber (T c) (bare_iff.mp ht c)
  rw [← Finset.prod_congr (show (Finset.univ:Finset Color) = _ from rfl)
    (fun c _ => he c),Fintype.prod_sum (κ:=fun _ : Color => Config L)]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : stripZero S = T
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun c _ => (ite_eq_left (congrFun h c)).symm
  rw [ite_eq_right h]
  obtain ⟨c,hc⟩ := not_forall.mp (mt funext h)
  exact (Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)).symm

lemma sum_erase_zeros (g : QuadSet L → ℝ) :
    (∑ S : QuadSet L, g (stripZero S) * ∏ c, siteRate (S c)) =
    ∑ T ∈ bareModes L, g T * ∏ c, probabilityR (T c) := by
  have he := Finset.sum_congr (show bareModes L = _ from rfl)
    (fun T ht => congrArg (g T * ·) (quad_fiber T ht))
  rw [← he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=bareModes L)]
  exact Finset.sum_congr rfl fun S _ => by
    simp [mul_ite,Finset.sum_ite_eq,strip_bare]

def selected (f : ℝ → ℝ) (T : QuadSet L) :=
  if wind T = 1 then Real.pi/4 * L * omegaR T * f (omegaR T) else 0

lemma bare_integral (L : ℕ) [NeZero L] (f : ℝ → ℝ) :
    (∫ x, f x ∂(vacLight L:Measure ℝ)) =
      ∑ T ∈ bareModes L, selected f T * ∏ c, probabilityR (T c) := by
  rw [vac_integral,← sum_erase_zeros]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [formWeight,rate_eq,selected,strip_energy,strip_wind]
  split
  · have hn := Lpos L
    field_simp
  simp

end Thermal
