module

public import Thermal.Product
public import Thermal.Statement

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

variable {S T ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
lemma energy_plus (E : ι → ℝ) (D : κ → ℝ) :
    plusJ (energy E) (energy D) = energy (plusE E D) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = k <;> by_cases e : j = l <;>
    simp [energy,plusE,plusJ,Matrix.diagonal_apply, h,e]

lemma Probe.J_zero (P : Probe S ι) : P.J 0 = 0 := by
  ext i j
  have h := P.deriv 0 i j
  simp only [smul_zero] at h
  simpa using h.unique (hasDerivAt_const (0 : ℝ) (P.K 0 i j))

omit [Fintype κ] [DecidableEq κ] in
lemma Probe.transformed (P : Probe S ι) (a : S → ℝ) (U : Matrix ι κ ℂ) (i j : κ) :
    HasDerivAt (fun t : ℝ => (Uᴴ * P.K (t • a) * U) i j) (-(Uᴴ * P.J a * U) i j) 0 := by
  have hd (k : ι) : HasDerivAt (fun t : ℝ => (Uᴴ * P.K (t • a)) i k)
      (-(Uᴴ * P.J a) i k) 0 := by
    simp only [Matrix.mul_apply, ← Finset.sum_neg_distrib, ← mul_neg]
    exact HasDerivAt.fun_sum fun l _ => (P.deriv a l k).const_mul (Uᴴ i l)
  simp only [Matrix.mul_apply, ← Finset.sum_neg_distrib, ← neg_mul]
  simp only [Matrix.mul_apply, ← Finset.sum_neg_distrib, ← neg_mul] at hd
  exact HasDerivAt.fun_sum (fun k _ => (hd k).mul_const (U k j))

lemma plus_deriv (P : Probe S ι) (B : Probe T κ) (a : S → ℝ) (b : T → ℝ)
    (i j : ι × κ) :
    HasDerivAt (fun t : ℝ => plusJ (P.K (t • a)) (B.K (t • b)) i j)
      (-(plusJ (P.J a) (B.J b)) i j) 0 := by
  simp only [plusJ, Matrix.of_apply, neg_add]
  apply HasDerivAt.add
  · split
    · exact P.deriv a _ _
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · split
    · exact B.deriv b _ _
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)

variable [Fintype T]

lemma Splits.remove [Nonempty κ] {P : Probe S ι} {B : Probe T κ} {e : T ↪ S}
    (h : Splits P B e) (β : ℝ) (f : ℝ → ℝ) (a : S → ℝ) (ha : ∀ t, a (e t) = 1) :
    P.opt β a f = B.opt β 1 f + P.opt β (off (Finset.univ.map e) a) f := by
  classical
  obtain ⟨n,hn,R,U,hl,hr,hk⟩ := h
  let _ : NeZero n := ⟨hn.ne'⟩
  let s := Finset.univ.map e
  have hc : Change P.E (plusE B.E R.E) U := by
    have h0 := hk 0
    rw [P.origin, show (0 : S → ℝ) ∘ e = 0 from rfl, B.origin,
      show off (Finset.univ.map e) (0 : S → ℝ) = 0 by ext; simp [off],
      R.origin, energy_plus] at h0
    refine ⟨hl, hr, ?_⟩
    rw [← h0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hr, Matrix.one_mul]
  have split_opt (b : S → ℝ) : P.opt β b f = B.opt β (b ∘ e) f + R.opt β (off s b) f := by
    have hJ : Uᴴ * P.J b * U = plusJ (B.J (b ∘ e)) (R.J (off s b)) := by
      ext i j
      have hd := P.transformed b U i j
      have ho (t : ℝ) : off (Finset.univ.map e) (t • b) = t • off s b := by
        ext k
        by_cases hi : k ∈ s <;> simp [off, ← show s = Finset.univ.map e from rfl, hi]
      simp_rw [hk, ho, show ∀ t : ℝ, (t • b) ∘ e = t • (b ∘ e) from fun _ => rfl] at hd
      exact neg_injective (hd.unique (plus_deriv B R _ _ _ _))
    unfold Probe.opt
    rw [← hc.resp, hJ, tensor_response]
  have hb : off s a ∘ e = 0 := by
    ext t
    simp [Function.comp,off,s]
  have hs : off s (off s a) = off s a := by
    ext x
    by_cases h : x ∈ s <;> simp [off,h]
  rw [split_opt a, split_opt (off s a), show a ∘ e = 1 from funext ha,hb,hs]
  simp only [Probe.opt,Probe.J_zero,response_zero,zero_add]

end Thermal
