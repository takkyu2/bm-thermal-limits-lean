module

public import Thermal.Cooling

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {L : ℕ} [NeZero L]

namespace CAR
variable {d : κ → Op ι} (c : CAR d)
include c
lemma fix_on {B : Op ι} (h : ∀ j, d j * B = 0) {l : List κ} (hl : l.Nodup) :
    vacOn d l * B = B := by
  induction l with
  | nil => simp [vacOn,emptyOp,ladder]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    have he : emptyOp (d i) * B = B := by
      have he := congrArg (· * B) (c.diag i)
      simpa only [Matrix.add_mul,numOp,Matrix.mul_assoc (d i)ᴴ,h,
        Matrix.mul_zero,add_zero,Matrix.one_mul] using he
    rw [c.build hi,Matrix.mul_assoc,he,ih ht]

variable [Fintype κ]
lemma fix {B : Op ι} (h : ∀ j, d j * B = 0) : vac d * B = B :=
  c.fix_on h (Finset.nodup_toList _)

lemma inv_vac {B : Op ι} (h : ∀ j, ∃ k z, d j * B = (z:ℂ) • (B * d k)) :
    vac d * (B * vac d) = B * vac d := by
  apply c.fix
  intro j
  obtain ⟨k,z,hz⟩ := h j
  rw [← Matrix.mul_assoc,hz,Matrix.smul_mul,Matrix.mul_assoc,c.kill,Matrix.mul_zero,smul_zero]

lemma scalar_vac {B : Op ι} (hc : Fintype.card ι = 2^Fintype.card κ)
    (h : ∀ j, ∃ k z, d j * B = (z:ℂ) • (B * d k)) :
    B * vac d = (vac d * B).trace • vac d := by
  rw [← (c.line hc).sandwich,Matrix.mul_assoc,c.inv_vac h]
end CAR

omit [DecidableEq ι] in
lemma minus_adj {A B : Op ι} (hb : Bᴴ = B) (h : A * B = -(B * A)) : Aᴴ * B = -(B * Aᴴ) := by
  have he := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,hb] at he
  rw [he,neg_neg]

namespace Wire
variable (w : Wire ι L)
omit [NeZero L] in
lemma parity_chi (m : Major L) :
    w.χ m * w.parityOp = -(w.parityOp * w.χ m) := by
  rw [χ,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc w.parityOp,w.parity_x,
    Matrix.neg_mul,smul_neg,neg_neg,Matrix.mul_assoc,Matrix.mul_assoc,
    parityOp,w.fc]

omit [NeZero L] in
lemma parity_mode (x : ℝ) :
    w.mode x * w.parityOp = -(w.parityOp * w.mode x) := by
  simp only [mode,linM,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum,
    w.parity_chi,smul_neg,Finset.sum_neg_distrib]

lemma parity_r (i : Fin L) : w.rAnn i * w.parityOp = -(w.parityOp * w.rAnn i) := by
  unfold rAnn
  split
  · simp only [rZero,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      w.parity_mode,smul_neg,← neg_add]
  · exact w.parity_mode _
lemma parity_project (S : Finset (Fin L)) :
    w.parityOp * sector w.rAnn S = sector w.rAnn S * w.parityOp := by
  let d := flipped w.rAnn S
  have h (j : Fin L) : ∃ k z, d j * w.parityOp = (z:ℂ) • (w.parityOp * d k) := by
    refine ⟨j,-1,?_⟩
    rw [neg_one_smul]
    unfold d flipped turn
    split
    · exact minus_adj (w.hf _).eq (w.parity_r _)
    exact w.parity_r _
  have he := (w.rAnn_car.flip_car S).inv_vac h
  change sector w.rAnn S * (w.parityOp * sector w.rAnn S) = w.parityOp * sector w.rAnn S at he
  have hh := congrArg Matrix.conjTranspose he
  have hp : w.parityOpᴴ = w.parityOp := (w.hf _).eq
  have hs : (sector w.rAnn S)ᴴ = sector w.rAnn S := vac_star _ _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp,hs,Matrix.mul_assoc,he] at hh
  exact hh
end Wire

lemma sign_of_involution {A P : Op ι} (p : Line P) (hA : A*A = 1)
    {z : ℂ} (h : A * P = z • P) : ∃ b, A * P = signB b • P := by
  have he : (z*z) • P = P := by
    rw [← smul_smul,← h,← Matrix.mul_smul,← h,← Matrix.mul_assoc,hA,Matrix.one_mul]
  have hh : z*z = 1 := by
    simpa [Matrix.trace_smul,p.tr] using congrArg Matrix.trace he
  rcases mul_eq_zero.mp (show (z-1)*(z+1) = 0 by linear_combination hh) with h₁|h₁
  · exact ⟨false,by rw [h,sub_eq_zero.mp h₁]; rfl⟩
  · exact ⟨true,by rw [h,eq_neg_of_add_eq_zero_left h₁]; rfl⟩

lemma ns_sign (L : ℕ) [NeZero L] :
    ∃ b, (chain L).parityOp * nsVac L = signB b • nsVac L := by
  have he := (chain L).ann_car.scalar_vac (B := (chain L).parityOp) (one_dim L)
    fun j => ⟨j,-1,by rw [neg_one_smul]; exact (chain L).parity_mode _⟩
  exact sign_of_involution (ns_line L) ((chain L).invF (every L)) he

def nsBit (L : ℕ) [NeZero L] : Bool := (ns_sign L).choose
lemma ns_parity (L : ℕ) [NeZero L] :
    (chain L).parityOp * nsVac L = signB (nsBit L) • nsVac L := (ns_sign L).choose_spec

def ramProj (L : ℕ) [NeZero L] (S : Finset (Fin L)) := sector (chain L).rAnn S
lemma ram_line (S : Finset (Fin L)) : Line (ramProj L S) :=
  (chain L).rAnn_car.sector_line (one_dim L) _

lemma ram_parity (S : Finset (Fin L)) :
    ∃ b, (chain L).parityOp * ramProj L S = signB b • ramProj L S :=
  sign_of_involution (ram_line S) ((chain L).invF (every L))
    ((ram_line S).eigen_on ((chain L).parity_project S))

end Thermal
