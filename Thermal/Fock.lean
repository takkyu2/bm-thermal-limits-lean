module

public import Thermal.Line

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype κ]

def flipped (d : κ → Op ι) (S : Finset κ) := turn d fun i => decide (i ∈ S)
def sector (d : κ → Op ι) (S : Finset κ) := vac (flipped d S)

@[simp] lemma sector_nil (d : κ → Op ι) : sector d ∅ = vac d := by
  have h : flipped d ∅ = d := by funext i; simp [flipped,turn]
  rw [sector,h]

namespace CAR
variable {d : κ → Op ι} (c : CAR d)
include c

omit [Fintype κ] in
lemma flip_car (S : Finset κ) : CAR (flipped d S) := c.rotate _
lemma sector_line (hc : Fintype.card ι = 2^Fintype.card κ) (S : Finset κ) :
    Line (sector d S) := (c.flip_car S).line hc
lemma on_sector (S : Finset κ) (i : κ) : numOp (d i) * sector d S =
    if i ∈ S then sector d S else 0 := by
  split
  · rename_i hi
    have h := (c.flip_car S).full i
    rw [show flipped d S i = (d i)ᴴ by simp [flipped,turn,hi],
      emptyOp, Matrix.conjTranspose_conjTranspose] at h
    exact h
  · rename_i hi
    have h := (c.flip_car S).kill i
    rw [show flipped d S i = d i by simp [flipped,turn,hi]] at h
    rw [numOp,sector,Matrix.mul_assoc,h,Matrix.mul_zero]

lemma orthogonal {S T : Finset κ} (h : S ≠ T) : sector d S * sector d T = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext h)
  have he : sector d S * (numOp (d i) * sector d T) =
      (numOp (d i) * sector d S)ᴴ * sector d T := by
    rw [Matrix.conjTranspose_mul,sector,vac,vac_star,numOp,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc (vacOn _ _)]
  rw [c.on_sector,c.on_sector] at he
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs,ht] at hi he
  · exact (show sector d S * sector d T = 0 by simpa [sector,vac,vac_star] using he.symm)
  · exact he

lemma resolve (hc : Fintype.card ι = 2^Fintype.card κ) : ∑ S, sector d S = 1 := by
  let P := ∑ S, sector d S
  have ha : Pᴴ = P := by simp only [P,Matrix.conjTranspose_sum,sector,vac,vac_star]
  have hb : P * P = P := by
    unfold P
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum,Finset.sum_eq_single S,(c.sector_line hc S).sq]
    · exact fun T _ h => c.orthogonal (Ne.symm h)
    · simp
  have ht : P.trace = (1:Op ι).trace := by
    unfold P
    rw [Matrix.trace_sum]
    simp [fun S => (c.sector_line hc S).tr,hc,Fintype.card_finset]
  apply sub_eq_zero.mp
  apply trace_sq_zero
  change ((P-1)ᴴ * (P-1)).trace = 0
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,ha,Matrix.sub_mul,Matrix.mul_sub,
    hb,Matrix.mul_one,Matrix.one_mul,sub_self,zero_sub,Matrix.trace_neg,Matrix.trace_sub,ht,
    sub_self,neg_zero]
end CAR

end Thermal
