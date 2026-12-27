module

public import Thermal.MoveChi

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma CAR.create {d : κ → Op ι} (c : CAR d) (hc : Fintype.card ι = 2^Fintype.card κ)
    {i : κ} {S : Finset κ} (hi : i ∉ S) :
    sector d (insert i S) = (d i)ᴴ * sector d S * d i := by
  let T := insert i S
  let Q := (d i)ᴴ * sector d S * d i
  have he : sector d T * Q = Q := by
    apply (c.flip_car T).fix
    intro j
    unfold Q
    rw [← mul_assoc,← mul_assoc]
    by_cases h : j = i
    · subst j
      rw [show flipped d T i = (d i)ᴴ by simp [T,flipped,turn],c.nil_adj,zero_mul,zero_mul]
    have ht : flipped d T j = flipped d S j := by simp [T,flipped,turn,h]
    have ha : anti (flipped d S j) (d i)ᴴ = 0 := by
      unfold flipped turn
      split
      · exact c.cc _ _
      exact c.cross h
    rw [ht,eq_neg_of_add_eq_zero_left ha,neg_mul,mul_assoc,sector,(c.flip_car S).kill,
      mul_zero,neg_zero,zero_mul]
  have hh : Q * sector d T = Q := by
    have ht := congrArg Matrix.conjTranspose he
    have hq : Qᴴ = Q := by simp [Q,(c.sector_line hc S).herm,mul_assoc]
    rwa [Matrix.conjTranspose_mul,hq,(c.sector_line hc T).herm] at ht
  have htr : Q.trace = 1 := by
    unfold Q
    rw [Matrix.trace_mul_cycle]
    have ht := (c.flip_car S).full i
    rw [show flipped d S i = d i by simp [flipped,turn,hi]] at ht
    exact (congrArg Matrix.trace ht).trans (c.sector_line hc S).tr
  have ht := (c.sector_line hc T).sandwich Q
  rw [he,hh,htr,one_smul] at ht
  exact ht.symm

variable {L : ℕ} [NeZero L]
def spinMomentum (S : Config L) := ∏ i ∈ S, ω L (ram i)^2

lemma trans_ram {b : Bool}
    (h : translate L false * ramProj L ∅ = signB b • ramProj L ∅) (S : Config L) :
    translate L false * ramProj L S = (signB b * spinMomentum S) • ramProj L S := by
  induction S using Finset.induction_on with
  | empty => simpa [spinMomentum] using h
  | @insert i S hi ih =>
    have he : ramProj L (insert i S) =
        ((chain L).rAnn i)ᴴ * ramProj L S * (chain L).rAnn i :=
      (chain L).rAnn_car.create (one_dim L) hi
    rw [he,← mul_assoc,← mul_assoc,trans_create,Matrix.smul_mul,mul_assoc,ih,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,smul_smul,spinMomentum,
      spinMomentum,Finset.prod_insert hi]
    ring_nf

lemma trans_ram_right {b : Bool}
    (h : translate L false * ramProj L ∅ = signB b • ramProj L ∅) (S : Config L) :
    ramProj L S * translate L false = (signB b * spinMomentum S) • ramProj L S := by
  have hh : ∑ T, ramProj L T = 1 := (chain L).rAnn_car.resolve (one_dim L)
  calc
    _ = ramProj L S * (translate L false * ∑ T, ramProj L T) := by rw [hh,mul_one]
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_eq_single S,trans_ram h,
        Matrix.mul_smul,(ram_line S).sq]
      · intro T _ ht
        rw [trans_ram h,Matrix.mul_smul,ramProj,ramProj,(chain L).rAnn_car.orthogonal ht.symm,
          smul_zero]
      simp

lemma trans_step {i : Fin L} (hi : i.val+1 < L) :
    translate L false * (chain L).X i = (chain L).X (i+1) * translate L true := by
  have he : i+1 ≠ 0 := by rw [ne_eq,Fin.ext_iff,next_val,Fin.val_zero]; split <;> omega
  rw [trans_X,carry,ite_eq_right he]
  simp [translate,Wire.Z,seamMul,signB,mul_assoc]

lemma branch_step {n b : Bool}
    (hn : translate L true * nsVac L = signB n • nsVac L)
    (hb : translate L false * ramProj L ∅ = signB b • ramProj L ∅)
    (S : Config L) {i : Fin L} (hi : i.val+1 < L) :
    branchAmp S (i+1) = (signB n * signB b * spinMomentum S) • branchAmp S i := by
  have he := congrArg (fun A => ramProj L S * A * nsVac L) (trans_step hi)
  rw [← mul_assoc,trans_ram_right hb,Matrix.smul_mul,Matrix.smul_mul,← mul_assoc,mul_assoc _ (translate L true) (nsVac L),
    hn,Matrix.mul_smul] at he
  have h1 : signB n * signB n = 1 := by cases n <;> simp [signB]
  rw [branchAmp,branchAmp,mul_assoc (signB _),← smul_smul,he,smul_smul,h1,one_smul]

def wind (S : QuadSet L) := ∏ c, spinMomentum (S c)

lemma branchQ_step (S : QuadSet L) {i : Fin L} (hi : i.val+1 < L) :
    branchQ S (i+1) = wind S • branchQ S i := by
  obtain ⟨n,hn⟩ := trans_ns_vac L
  obtain ⟨b,hb⟩ := trans_r_vac L
  ext x y
  simp only [branchQ,bundle_apply,branch_step hn hb _ hi,Matrix.smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,wind]
  have h4 : (signB n * signB b)^Fintype.card Color = 1 := by
    cases n <;> cases b <;> norm_num [signB,Color]
  rw [← mul_pow,h4,one_mul]

lemma branchQ_eq (S : QuadSet L) (i : Fin L) :
    branchQ S i = wind S ^ i.val • branchQ S 0 := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => simp
  | succ i ih =>
    let j : Fin L := ⟨i,by omega⟩
    have he : (⟨i+1,hi⟩:Fin L) = j+1 :=
      Fin.ext (by rw [next_val]; simp only [j]; split <;> omega)
    change branchQ S ⟨i+1,hi⟩ = wind S ^ (i+1) • branchQ S 0
    rw [he,branchQ_step S (i:=j) hi,show branchQ S j = _ from ih j.isLt,smul_smul,pow_succ']

lemma wind_pow (S : QuadSet L) : wind S ^ L = 1 := by
  simp only [wind,spinMomentum,← Finset.prod_pow,← pow_mul,ωram,Finset.prod_const_one]

lemma selection_rule (S : QuadSet L) :
    branchSum S = if wind S = 1 then (L:ℂ) • branchQ S 0 else 0 := by
  rw [branchSum]
  rw [Finset.sum_congr rfl (fun j _ => branchQ_eq S j),← Finset.sum_smul]
  split
  · rename_i h; simp [h]
  rename_i h
  have hh : ∑ j : Fin L, wind S ^ j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => wind S^n)]
    exact (mul_eq_zero.mp ((geom_sum_mul (wind S) L).trans (sub_eq_zero.mpr (wind_pow S)))).resolve_right
      (sub_ne_zero.mpr h)
  rw [hh,zero_smul]

def siteRate (S : Config L) := ((branchAmp S 0)ᴴ * branchAmp S 0).trace.re

lemma siteRate_nn (S : Config L) : 0 ≤ siteRate S := by
  rw [siteRate,tr_sq,Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma siteRate_trace (S : Config L) :
    ((branchAmp S 0)ᴴ * branchAmp S 0).trace = (siteRate S:ℂ) := by
  rw [siteRate,tr_sq,Complex.ofReal_re]

lemma rate_eq (S : QuadSet L) : totalRate S =
    if wind S = 1 then (L:ℝ)^2 * ∏ c, siteRate (S c) else 0 := by
  rw [totalRate,selection_rule]
  split
  · rw [Matrix.conjTranspose_smul,Complex.star_def,map_natCast,Matrix.smul_mul,
      Matrix.mul_smul,branchQ,bundle_adj,bundle_mul,Matrix.trace_smul,Matrix.trace_smul,
      bundle_tr,smul_eq_mul,smul_eq_mul]
    simp only [siteRate_trace,← Complex.ofReal_prod,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,Complex.ofReal_re,pow_two,mul_assoc]
  simp

end Thermal
