module

public import Thermal.Strand

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]
lemma disp_nn {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ L) : 0 ≤ Wire.disp L x := by
  have hL := Lpos L
  apply mul_nonneg (by norm_num)
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by unfold angle; positivity)
  rw [angle,div_le_iff₀ hL]
  gcongr

lemma disp_left {x : ℝ} (h : 0 ≤ x) (hx : 2*x ≤ L) : 8*x/L ≤ Wire.disp L x := by
  have hL := Lpos L
  have ha : angle L x ≤ Real.pi / 2 := by
    rw [angle,div_le_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have he : 2/Real.pi * angle L x = 2*x/L := by
    unfold angle
    field_simp
  have hh := Real.mul_le_sin (by unfold angle; positivity) ha
  rw [he] at hh
  unfold Wire.disp
  rw [show 8*x/L = 4*(2*x/L) by ring]
  linarith

lemma disp_rev (x : ℝ) : Wire.disp L (L-x) = Wire.disp L x := by
  have hL := Lpos L
  have hu : angle L (L-x) = Real.pi - angle L x := by
    unfold angle
    field_simp
  rw [Wire.disp,hu,Real.sin_pi_sub,Wire.disp]

omit [DecidableEq ι] in
lemma Ensemble.real_mul (ρ : Ensemble ι) (r : ℝ) (A : Op ι) :
    ρ.obs ((r:ℂ) • A) = r * ρ.obs A := by
  rw [obs_eq,obs_eq,map_smul,smul_eq_mul,Complex.re_ofReal_mul]

omit [DecidableEq ι] in
lemma Ensemble.killed (ρ : Ensemble ι) {A : Op ι} (h : A * ρ.W = 0) :
    ρ.obs (numOp A) = 0 := by
  rw [numOp,ρ.normSq,h]
  simp

lemma Ensemble.occ_le (ρ : Ensemble ι) {A : Op ι} (h : anti A Aᴴ = 1) :
    ρ.obs (numOp A) ≤ 1 := by
  have he := ρ.positive Aᴴ
  rw [Matrix.conjTranspose_conjTranspose] at he
  rw [anti] at h
  have hh := congrArg ρ.obs h
  rw [map_add,ρ.obs_one] at hh
  unfold numOp
  linarith

def E0 (f : Fin L → ℝ) := ∑ j, -(Wire.disp L (f j) / 2)
def costQ (w : Wire ι L) (ρ : Ensemble ι) :=
  ∑ j, Wire.disp L (ns j) * ρ.obs (numOp (w.ann j))
def countQ (w : Wire ι L) (ρ : Ensemble ι) :=
  ∑ j, ρ.obs (numOp (w.ann j))

lemma costQ_nn (w : Wire ι L) (ρ : Ensemble ι) : 0 ≤ costQ w ρ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (disp_nn (ns_lo j).le (ns_hi j).le) (ρ.positive _)
omit [NeZero L] in
lemma countQ_nn (w : Wire ι L) (ρ : Ensemble ι) : 0 ≤ countQ w ρ :=
  Finset.sum_nonneg fun _ _ => ρ.positive _

lemma costQ_eq (w : Wire ι L) (ρ : Ensemble ι) :
    ρ.obs (w.quad (-1)) = E0 (@ns L) + costQ w ρ := by
  rw [w.quad_NS,map_sum,E0,costQ,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Wire.weighted,map_sub,ρ.real_mul,ρ.real_mul,ρ.obs_one,mul_one,
    sub_eq_neg_add,numOp]

def refState (L : ℕ) [NeZero L] := (ground_line L).state

lemma good_low (w : Wire ι L) [Nonempty ι] (ρ : Ensemble ι) :
    |ρ.obs w.spinH - (E0 (@ns L) + costQ w ρ)| ≤ 2 := by
  rw [← costQ_eq,← map_sub]
  exact (ρ.obs_bound _).trans w.spin_close

lemma ground_cost (c : Color) : costQ (strand L c) (refState L) = 0 := by
  apply Finset.sum_eq_zero
  exact fun j _ => by rw [Ensemble.killed _ (ground_kill c j),mul_zero]

lemma row_bound (μ : ℝ) (c : Color) (ρ : Ensemble (Row L)) :
    (refState L).obs (ringH μ (clearRow L)) + costQ (strand L c) ρ ≤
      ρ.obs (ringH μ (clearRow L)) + 16 := by
  have hr (d : Color) :
      (refState L).obs (strand L d).spinH + costQ (strand L d) ρ ≤
        ρ.obs (strand L d).spinH + 4 := by
    have h := (abs_le.mp (good_low (strand L d) (refState L))).2
    rw [ground_cost] at h
    linarith [(abs_le.mp (good_low (strand L d) ρ)).1]
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun d _ => hr d)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hp
  have hs : ∑ _ : Color, (4:ℝ) = 16 := by norm_num [Color]
  rw [hs] at hp
  have hq := Finset.single_le_sum (f := fun d => costQ (strand L d) ρ)
    (fun d _ => costQ_nn _ _) (Finset.mem_univ c)
  rw [ringH_clear,map_sub,map_sum,Ensemble.real_mul,Ensemble.obs_one,
    map_sub,map_sum,Ensemble.real_mul,Ensemble.obs_one]
  linarith

lemma thermal_cost {μ β : ℝ} (hμ : InWindow μ) (hb : 0 < β) (c : Color) :
    (traceM μ β L).avg (fun x => costQ (strand L c) (eigenM μ x)) ≤
      16 + L * Real.log 32 / β := by
  have h := (traceM μ β L).mono fun x => row_bound μ c (eigenM μ x)
  rw [Law.add,Law.const,Law.add,Law.const] at h
  have hh := near_full hμ hb (refState L)
  unfold filledEnergy at hh
  linarith [defectCount_nonneg μ β L]

end Thermal
