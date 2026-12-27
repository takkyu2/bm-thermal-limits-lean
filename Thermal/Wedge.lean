module

public import Thermal.Raising

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def wedge (f : Fin n → Op ι) := (List.ofFn f).prod

lemma wedge_empty (f : Fin 0 → Op ι) : wedge f = 1 := by simp [wedge]
lemma wedge_cons (f : Fin (n+1) → Op ι) :
    wedge f = f 0 * wedge (fun j => f j.succ) := by simp [wedge,List.ofFn_succ]

lemma wedge_skip (f : Fin (n+2) → Op ι) (j : Fin (n+1)) :
    wedge (fun k => f (j.succ.succAbove k)) =
      f 0 * wedge (fun k => f (j.succAbove k).succ) := by
  rw [wedge_cons]
  simp only [Fin.succ_succAbove_zero,Fin.succ_succAbove_succ]

lemma move_across {X P : Op ι} (hx : X * P = 0)
    (f : Fin (n+1) → Op ι) (c : Fin (n+1) → ℂ)
    (ha : ∀ i, anti X (f i) = c i • (1:Op ι)) :
    X * (wedge f * P) = ∑ j, ((-1:ℂ)^j.val * c j) • (wedge (fun k => f (j.succAbove k)) * P) := by
  induction n with
  | zero =>
    have he : X * f 0 = c 0 • (1:Op ι) - f 0 * X := eq_sub_of_add_eq (ha 0)
    rw [wedge_cons f,← mul_assoc X,← mul_assoc X,he,Fin.sum_univ_succ]
    simp [wedge_empty,sub_mul,mul_assoc,hx]
  | succ n ih =>
    have he : X * f 0 = c 0 • (1:Op ι) - f 0 * X := eq_sub_of_add_eq (ha 0)
    rw [wedge_cons f,mul_assoc,← mul_assoc,he,sub_mul,Matrix.smul_mul,one_mul,
      mul_assoc,Fin.sum_univ_succ,Fin.succAbove_zero,Fin.val_zero,pow_zero,one_mul,
      ih (fun i => f i.succ) (fun i => c i.succ) (fun i => ha i.succ)]
    simp only [wedge_skip,Fin.val_succ,pow_succ',one_mul,neg_mul,neg_smul,
      Finset.sum_neg_distrib,Finset.mul_sum,Matrix.mul_smul,mul_assoc,sub_eq_add_neg]

lemma contracted_det (a b : Fin n → Op ι) (P : Op ι) (C : Matrix (Fin n) (Fin n) ℂ)
    (hp : ∀ i, (a i)ᴴ * P = 0)
    (ha : ∀ i j, anti (a i)ᴴ (b j) = C i j • (1:Op ι)) :
    (wedge a)ᴴ * (wedge b * P) = C.det • P := by
  induction n with
  | zero => simp [wedge_empty,Matrix.det_fin_zero]
  | succ n ih =>
    rw [wedge_cons a,Matrix.conjTranspose_mul,mul_assoc,move_across (hp 0) b (C 0) (ha 0),
      Finset.mul_sum,Matrix.det_succ_row_zero,Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul,ih _ _ (C.submatrix Fin.succ j.succAbove) (fun i => hp i.succ)
      (fun i k => ha i.succ (j.succAbove k)),smul_smul]

def dualF (d : Fin n → Op ι) := fun i => (d i)ᴴ

lemma CAR.dualF_car {d : Fin n → Op ι} (c : CAR d) : CAR (dualF d) :=
  ⟨c.cc,fun i j => by simp only [dualF,Matrix.conjTranspose_conjTranspose,c.ca]⟩

lemma CAR.vac_full_list {d : Fin n → Op ι} (c : CAR d)
    (l : List (Fin n)) (h : ∀ i, i ∈ l) (hn : l.Nodup) : vacOn d l = vac d := by
  have he := c.subset (l := l) (l' := Finset.univ.toList) (fun i _ => by simp)
    hn (Finset.nodup_toList _)
  have hh := c.subset (l := Finset.univ.toList) (l' := l) (fun i _ => h i)
    (Finset.nodup_toList _) hn
  have ht := congrArg Matrix.conjTranspose hh
  rw [Matrix.conjTranspose_mul,vac_star,vac_star,he] at ht
  exact ht.symm

lemma ladder_adj (d : Fin n → Op ι) (l : List (Fin n)) :
    (ladder (dualF d) l)ᴴ = ladder d l.reverse := by
  induction l with
  | nil => simp [ladder]
  | cons i l ih =>
    simp only [ladder,List.map_cons,List.prod_cons,Matrix.conjTranspose_mul,dualF,
      Matrix.conjTranspose_conjTranspose,List.reverse_cons,List.map_append,List.map_nil,
      List.prod_append,List.prod_nil,mul_one]
    exact congrArg (· * d i) ih

lemma CAR.wedge_left {d : Fin n → Op ι} (c : CAR d) :
    (wedge (dualF d))ᴴ * wedge (dualF d) = vac d := by
  let l := List.ofFn (id : Fin n → Fin n)
  have h : wedge (dualF d) = ladder (dualF d) l := by simp [l,wedge,ladder,List.map_ofFn]
  rw [h,← c.vac_full_list l.reverse (by simp [l]) (by simp [l,List.nodup_ofFn,Function.injective_id])]
  rw [vacOn,emptyOp,← ladder_adj,Matrix.conjTranspose_conjTranspose]

lemma CAR.wedge_right {d : Fin n → Op ι} (c : CAR d) :
    wedge (dualF d) * (wedge (dualF d))ᴴ = vac (dualF d) := by
  let l := List.ofFn (id : Fin n → Fin n)
  have h : wedge (dualF d) = ladder (dualF d) l := by simp [l,wedge,ladder,List.map_ofFn]
  rw [h,← c.dualF_car.vac_full_list l (by simp [l]) (by simp [l,List.nodup_ofFn,Function.injective_id])]
  rfl

lemma Line.equals {P Q : Op ι} (p : Line P) (hq : Qᴴ = Q) (htr : Q.trace = 1)
    (h : P * Q = Q) : Q = P := by
  have hh := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,hq,p.herm] at hh
  have hs := p.sandwich Q
  rwa [h,hh,htr,one_smul] at hs

lemma CAR.flip_transpose {d : Fin n → Op ι} (c : CAR d) (hc : Fintype.card ι = 2^Fintype.card (Fin n))
    {K : Op ι} (hk : Kᴴ * K = 1)
    (h : ∀ i, ∃ z : ℂ, (d i)ᴴ * K = z • (K * ((d i)ᴴ)ᵀ)) :
    K * (vac d)ᵀ * Kᴴ = vac (dualF d) := by
  apply (c.dualF_car.line hc).equals
  · have hh : ((vac d)ᵀ)ᴴ = (vac d)ᵀ := by
      ext i j
      exact congrFun (congrFun (c.line hc).herm j) i
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hh,
      Matrix.conjTranspose_conjTranspose,← mul_assoc]
  · rw [Matrix.trace_mul_cycle,hk,one_mul,Matrix.trace_transpose,(c.line hc).tr]
  apply c.dualF_car.fix
  intro i
  obtain ⟨z,hz⟩ := h i
  have he := congrArg Matrix.conjTranspose (c.kill i)
  rw [Matrix.conjTranspose_mul,(c.line hc).herm,Matrix.conjTranspose_zero] at he
  rw [dualF,← mul_assoc,← mul_assoc,hz,Matrix.smul_mul,mul_assoc,
    ← Matrix.transpose_mul,he,Matrix.transpose_zero,mul_zero,smul_zero,zero_mul]

lemma wedge_support {B P Q : Op ι} (hp : Bᴴ * B = P) (hs : P * P = P) (hq : B * Bᴴ = Q) :
    Q * B = B := by
  have hh : B * P = B := by
    apply sub_eq_zero.mp
    apply zero_from_sq
    have hh : Pᴴ = P := by rw [← hp,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hh,Matrix.sub_mul,mul_assoc,
      Matrix.mul_sub,← mul_assoc Bᴴ,hp,hs,sub_self,mul_zero,sub_self]
  rw [← hq,mul_assoc,hp,hh]

lemma wedge_sandwich {B P Q : Op ι} (p : Line P) (hp : Bᴴ * B = P) (q : Line Q)
    (hq : B * Bᴴ = Q) (A : Op ι) : B * A * Bᴴ = (P * A).trace • Q := by
  have hb := wedge_support hp p.sq hq
  have ha : Bᴴ * Q = Bᴴ := by
    have h := congrArg Matrix.conjTranspose hb
    rwa [Matrix.conjTranspose_mul,q.herm] at h
  have hs := q.sandwich (B * A * Bᴴ)
  rw [← mul_assoc,← mul_assoc,hb,mul_assoc _ Bᴴ,ha,
    Matrix.trace_mul_cycle,hp] at hs
  exact hs

end Thermal
