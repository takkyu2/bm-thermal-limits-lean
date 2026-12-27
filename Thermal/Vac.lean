module

public import Thermal.Car
public import Thermal.Defect

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
omit [DecidableEq κ] in
lemma vac_star (d : κ → Op ι) (l : List κ) : (vacOn d l)ᴴ = vacOn d l :=
  empty_herm _

namespace CAR
variable {d : κ → Op ι} (c : CAR d)
include c

lemma drop {i : κ} {l : List κ} (h : i ∈ l) (hn : l.Nodup) :
    d i * vacOn d l = 0 := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
    rw [c.build hj]
    rcases List.mem_cons.mp h with rfl|hi
    · rw [← Matrix.mul_assoc,c.away hj,Matrix.mul_assoc,emptyOp,← Matrix.mul_assoc (d i),c.nil,
        Matrix.zero_mul,Matrix.mul_zero]
    rw [← Matrix.mul_assoc,ih hi hl,Matrix.zero_mul]

lemma absorb_vac {i : κ} {l : List κ} (h : i ∈ l) (hn : l.Nodup) :
    emptyOp (d i) * vacOn d l = vacOn d l := by
  have ht := congrArg (· * vacOn d l) (c.diag i)
  simpa only [Matrix.add_mul,numOp,Matrix.mul_assoc (d i)ᴴ,c.drop h hn,
    Matrix.mul_zero,add_zero,Matrix.one_mul] using ht

lemma subset {l l' : List κ} (h : ∀ i ∈ l, i ∈ l') (hn : l.Nodup) (hn' : l'.Nodup) :
    vacOn d l * vacOn d l' = vacOn d l' := by
  induction l with
  | nil => simp [vacOn,emptyOp,ladder]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    rw [c.build hi,Matrix.mul_assoc,c.absorb_vac (h i List.mem_cons_self) hn']
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) hl

lemma tr_vac {l : List κ} (hn : l.Nodup) :
    (vacOn d l).trace * 2^l.length = Fintype.card ι := by
  induction l with
  | nil => simp [vacOn,emptyOp,ladder]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    have he : (vacOn d l * emptyOp (d i)).trace = (vacOn d l * numOp (d i)).trace := by
      rw [emptyOp,← Matrix.mul_assoc,← c.away hi,Matrix.mul_assoc,
        Matrix.trace_mul_comm,Matrix.mul_assoc,numOp]
    have ht := congrArg (fun A => (vacOn d l * A).trace) (c.diag i)
    rw [Matrix.mul_add,Matrix.trace_add,← he,Matrix.mul_one] at ht
    rw [c.build hi,List.length_cons,pow_succ',← mul_assoc,mul_two,ht,ih hl]

end CAR

def vac [Fintype κ] (d : κ → Op ι) := vacOn d (Finset.univ : Finset κ).toList

structure Line (P : Op ι) : Prop where
  herm : Pᴴ = P
  sq : P * P = P
  tr : P.trace = 1

namespace CAR
variable [Fintype κ] {d : κ → Op ι} (c : CAR d)
include c

lemma kill (i : κ) : d i * vac d = 0 :=
  c.drop (by simp) (Finset.nodup_toList _)
lemma full (i : κ) : emptyOp (d i) * vac d = vac d :=
  c.absorb_vac (by simp) (Finset.nodup_toList _)
lemma line (hc : Fintype.card ι = 2^Fintype.card κ) : Line (vac d) := by
  refine ⟨vac_star _ _,c.subset (fun _ h => h) (Finset.nodup_toList _) (Finset.nodup_toList _),?_⟩
  have h := c.tr_vac (Finset.nodup_toList (Finset.univ : Finset κ))
  rw [hc,Finset.length_toList,Finset.card_univ,Nat.cast_pow,Nat.cast_ofNat] at h
  apply mul_right_cancel₀ (show (2:ℂ)^Fintype.card κ ≠ 0 from pow_ne_zero _ (by norm_num))
  rw [one_mul]
  exact h
end CAR

end Thermal
