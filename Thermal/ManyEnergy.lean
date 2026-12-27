module

public import Thermal.StateEnergy

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma slot_act {A B : OneOp L} {e : ℂ} (he : A*B = e • B)
    {F : Color → OneOp L} (c : Color) (hc : F c = B) :
    slot c A * bundle F = e • bundle F := by
  rw [slot_eq,bundle_mul]
  ext x y
  rw [bundle_apply,Matrix.smul_apply,bundle_apply]
  let g (d : Color) := F d (colors L x d) (colors L y d)
  rw [show (∏ d, F d (colors L x d) (colors L y d)) = ∏ d, g d by rfl,
    ← Finset.mul_prod_erase _ g (Finset.mem_univ c),smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),← mul_assoc]
  congr 1
  · unfold g
    rw [ite_eq_left rfl,hc,he,Matrix.smul_apply,smul_eq_mul]
  · exact Finset.prod_congr rfl fun d hd => by
      rw [ite_eq_right (Finset.mem_erase.mp hd).1,Matrix.one_mul]


def rowRef (μ : ℝ) (L : ℕ) [NeZero L] := rowHam μ (clearRow L) (nsBit L)

lemma rowRef_eq (μ : ℝ) :
    rowRef μ L = (∑ c, slot c (Srow L)) - ((L*μ:ℝ):ℂ) • (1:Op (Row L)) := by
  have hs (i : Fin L) :
      gate μ (clearRow L) (nsBit L) i =
        ∑ c, slot c (- (chain L).Z i +
          (chain L).seam (-signB (nsBit L)) i 1) - (μ:ℂ) • 1 := by
    rw [gate_good μ _ rfl rfl]
    have he (c : Color) : slot c ((chain L).seam (-signB (nsBit L)) i 1) =
        -((seamJ (nsBit L) i:ℂ) • (strand L c).bond i) := by
      cases h : nsBit L <;> by_cases g : i.val+1 = L <;>
        simp [Wire.seam,signB,g,seamJ,slot_bond]
    simp only [map_add,map_neg,he,slot_Z,strand_Z,Finset.sum_add_distrib,
      Finset.sum_neg_distrib,← Finset.smul_sum,Complex.ofReal_neg,neg_smul,drive]
    abel
  rw [rowRef,rowHam]
  simp only [hs,Finset.sum_sub_distrib,Srow,Wire.signedH,map_sum]
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Complex.ofReal_mul,Complex.ofReal_natCast]

lemma row_act (μ : ℝ) (F : Color → OneOp L) (e : Color → ℝ)
    (h : ∀ c, Srow L * F c = (e c:ℂ) • F c) :
    rowRef μ L * bundle F = (((∑ c, e c) - L*μ:ℝ):ℂ) • bundle F := by
  rw [rowRef_eq,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Finset.sum_mul,
    Complex.ofReal_sub,sub_smul,Complex.ofReal_sum,Finset.sum_smul]
  exact congrArg (· - _) (Finset.sum_congr rfl fun c _ => slot_act (h c) _ rfl)

abbrev QuadSet (L : ℕ) := Color → Config L
def eRef (L : ℕ) (μ : ℝ) := 4 * nsE L - L*μ
def omegaR (S : QuadSet L) := ∑ c, gapR L (S c)
def branchQ (S : QuadSet L) (j : Fin L) := bundle fun c => branchAmp (S c) j
def branchSum (S : QuadSet L) := ∑ j, branchQ S j

lemma ground_eigen (μ : ℝ) :
    rowRef μ L * ground L = (eRef L μ:ℂ) • ground L := by
  simpa [ground,eRef,Color] using
    row_act μ (fun _ => nsVac L) (fun _ => nsE L) (fun _ => vac_energy L)

lemma excited_eigen (μ : ℝ) (S : QuadSet L) :
    rowRef μ L * branchSum S = ((omegaR S + eRef L μ:ℝ):ℂ) • branchSum S := by
  have he : omegaR S + eRef L μ = ∑ c, ramE L (S c) - L*μ := by
    simp [omegaR,eRef,gapR,Finset.sum_sub_distrib,Color]
  rw [branchSum,Finset.mul_sum,Finset.smul_sum,he]
  exact Finset.sum_congr rfl fun j _ => row_act μ _ _ (fun c => branch_energy _ j)

def bigProj (S : QuadSet L) := bundle (fun c => ramProj L (S c))
lemma big_line (S : QuadSet L) : Line (bigProj S) := bundle_line fun _ => ram_line _

lemma big_resolve : ∑ S : QuadSet L, bigProj S = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [bigProj,bundle_apply]
  rw [← Fintype.prod_sum (κ := fun _ : Color => Config L)
    (fun c T => ramProj L T (colors L x c) (colors L y c))]
  simp only [← Matrix.sum_apply,ramProj,(chain L).rAnn_car.resolve (one_dim L)]
  exact congrArg (fun A : Op (Row L) => A x y) bundle_one

lemma whole_order (L : ℕ) : wholeO (clearRow L) = ∑ j : Fin L, orderOp j :=
  Finset.sum_congr rfl fun _ _ => spin_good rfl

lemma branch_eq (S : QuadSet L) :
    bigProj S * wholeO (clearRow L) * ground L = branchSum S := by
  rw [whole_order,Finset.mul_sum,Finset.sum_mul]
  simp only [bigProj,orderOp,ground,branchSum,branchQ,branchAmp,bundle_mul]

lemma branch_all :
    ∑ S : QuadSet L, branchSum S = wholeO (clearRow L) * ground L := by
  simp only [← branch_eq,← Finset.sum_mul,big_resolve,Matrix.one_mul]

end Thermal
