module

public import Thermal.Overlap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

variable {L : ℕ}

def blades (l : List (Major L)) := ladder (chain L).χ l

lemma blade_act (m : Major L) (l : List (Major L)) (hn : l.Nodup) :
    (chain L).χ m * blades l = ((-1:ℂ)^l.length * signB (decide (m ∈ l))) •
      (blades l * (chain L).χ m) := by
  induction l with
  | nil => simp [blades,ladder,signB]
  | cons n l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hn
    have he : blades (n::l) = (chain L).χ n * blades l := by simp [blades,ladder]
    rw [he,List.length_cons,pow_succ,← mul_assoc]
    by_cases h : m = n
    · subst n
      rw [ih hl,Matrix.smul_mul,mul_assoc (blades l),Wire.χsq,mul_one,one_mul]
      simp [hn,signB,smul_smul,← mul_pow]
    have ht := (chain L).χCAR m n
    rw [ite_eq_right h] at ht
    rw [eq_neg_of_add_eq_zero_left ht,neg_mul,mul_assoc,ih hl,Matrix.mul_smul,← mul_assoc]
    simp [h,neg_smul]

lemma blade_unit (l : List (Major L)) : (blades l)ᴴ * blades l = 1 := by
  induction l with
  | nil => simp [blades,ladder]
  | cons m l ih =>
    rw [show blades (m::l) = (chain L).χ m * blades l by simp [blades,ladder],
      Matrix.conjTranspose_mul,Wire.χherm,mul_assoc,← mul_assoc ((chain L).χ m),Wire.χsq,one_mul,ih]

def conjugator (L : ℕ) := blades (List.ofFn (@oddM L))

lemma conj_chi (m : Major L) :
    (chain L).χ m * conjugator L = (-1:ℂ)^L • (conjugator L * ((chain L).χ m)ᵀ) := by
  have hi : Function.Injective (@oddM L) := by
    intro i j h
    simpa using congrArg siteM h
  have hn := List.nodup_ofFn.mpr hi
  rw [conjugator,blade_act _ _ hn,List.length_ofFn,chi_transpose,Matrix.mul_smul,smul_smul]
  obtain ⟨j,rfl|rfl⟩ := major_cases m
  · have he (i : Fin L) : oddM i ≠ evenM j := by simp only [Fin.ext_iff,oddM,evenM,ne_eq]; omega
    have ht : evenM j ∉ List.ofFn (@oddM L) := by simp [List.mem_ofFn,he]
    rw [decide_eq_false ht,show (-1:ℂ)^(evenM j).val = 1 from
      Even.neg_one_pow (even_two_mul _)]
    rfl
  · have ht : oddM j ∈ List.ofFn (@oddM L) := List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [decide_eq_true ht,show (-1:ℂ)^(oddM j).val = -1 from
      Odd.neg_one_pow (odd_two_mul_add_one _)]
    rfl

lemma conj_mode (x : ℝ) :
    (chain L).mode x * conjugator L = (-1:ℂ)^L • (conjugator L * ((chain L).mode x)ᵀ) := by
  simp only [Wire.mode,Wire.linM,Matrix.smul_mul,Finset.sum_mul,conj_chi,Matrix.transpose_smul,
    Matrix.transpose_sum,Matrix.mul_smul,Finset.mul_sum,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring_nf

variable [NeZero L]

lemma conj_r (S : Config L) : Transforms (conjugator L) (flipped (chain L).rAnn S) := by
  intro i
  refine ⟨(-1:ℂ)^L,?_⟩
  by_cases h : i = 0
  · subst i
    by_cases hs : (0:Fin L) ∈ S <;>
      simp only [flipped,turn,hs,Wire.rAnn,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,
        Wire.rZero,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.smul_mul,
        add_mul,conj_mode,Wire.mode_adj,Matrix.transpose_smul,Matrix.transpose_add,
        Matrix.mul_smul,mul_add,smul_add,smul_smul] <;> ring_nf
  by_cases hs : i ∈ S <;>
    simp [flipped,turn,hs,Wire.rAnn,h,Wire.mode_adj,conj_mode]

lemma X_chi (L : ℕ) [NeZero L] : (chain L).X 0 = (chain L).χ (evenM 0) := by
  have hh : belowM (evenM (0:Fin L)) = blank L := by funext i; simp [belowM,evenM,blank]
  rw [Wire.χeven,hh,Wire.f0,mul_one]

lemma mode_X (x : ℝ) :
    anti ((chain L).mode x) ((chain L).X 0) = (2*amp L) • (1:OneOp L) := by
  rw [X_chi,Wire.mode_chi]
  simp [evenM]

def xAnn (j : Fin L) := (chain L).X 0 * (chain L).ann j * (chain L).X 0

lemma xAnn_star (j : Fin L) :
    (xAnn j)ᴴ = (2*amp L) • (chain L).X 0 - (chain L).mode (-ns j) := by
  have h := eq_sub_of_add_eq (mode_X (L:=L) (-ns j))
  rw [xAnn,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,((chain L).hx _).eq,
    Wire.ann,Wire.mode_adj,h,mul_sub,Matrix.mul_smul,mul_one,← mul_assoc,Wire.xx,one_mul]

lemma conj_x (L : ℕ) [NeZero L] : Transforms (conjugator L) (@xAnn L _) := by
  intro j
  refine ⟨(-1:ℂ)^L,?_⟩
  rw [xAnn_star,X_chi,Matrix.sub_mul,Matrix.smul_mul,conj_chi,conj_mode,Matrix.transpose_sub,
    Matrix.transpose_smul,mul_sub,Matrix.mul_smul,smul_sub,smul_comm (2*amp L)]

def reflectX (A : OneOp L) := (chain L).X 0 * A * (chain L).X 0

lemma reflect_mul (A B : OneOp L) : reflectX A * reflectX B = reflectX (A*B) := by
  unfold reflectX
  rw [mul_assoc _ _ (_ * _),mul_assoc _ _ ((chain L).X 0),← mul_assoc ((chain L).X 0),
    ← mul_assoc ((chain L).X 0),Wire.xx,one_mul,mul_assoc]
  simp only [mul_assoc]

lemma reflect_ad (A : OneOp L) : (reflectX A)ᴴ = reflectX Aᴴ := by
  simp [reflectX,((chain L).hx _).eq,mul_assoc]

lemma reflect_anti (A B : OneOp L) :
    anti (reflectX A) (reflectX B) = reflectX (anti A B) := by
  rw [anti,reflect_mul,reflect_mul,anti]
  simp only [reflectX,mul_add,add_mul]

lemma xAnn_car (L : ℕ) [NeZero L] : CAR (@xAnn L _) where
  aa i j := by
    change anti (reflectX ((chain L).ann i)) (reflectX ((chain L).ann j)) = _
    rw [reflect_anti,(chain L).ann_car.aa]; simp [reflectX]
  ac i j := by
    change anti (reflectX ((chain L).ann i)) (reflectX ((chain L).ann j))ᴴ = _
    rw [reflect_ad,reflect_anti,(chain L).ann_car.ac]
    split <;> simp [reflectX,Wire.xx]

lemma xVac (L : ℕ) [NeZero L] : reflectX (nsVac L) = vac (@xAnn L _) := by
  apply ((xAnn_car L).line (one_dim L)).equals
  · rw [reflect_ad,(ns_line L).herm]
  · rw [reflectX,Matrix.trace_mul_cycle,Wire.xx,one_mul,(ns_line L).tr]
  apply (xAnn_car L).fix
  intro i
  change reflectX ((chain L).ann i) * reflectX (vac (chain L).ann) = _
  rw [reflect_mul,(chain L).ann_car.kill]
  simp [reflectX]

lemma siteRate_det (S : Config L) (C : Matrix (Fin L) (Fin L) ℂ)
    (h : ∀ i j, anti (flipped (chain L).rAnn S i) (xAnn j)ᴴ = C i j • (1:OneOp L)) :
    siteRate S = ‖C.det‖ := by
  rw [overlap_det ((chain L).rAnn_car.flip_car S) (xAnn_car L) (one_dim L)
      (blade_unit (List.ofFn (@oddM L))) (conj_r S) (conj_x L) C h,← xVac]
  have hh := siteRate_trace S
  rw [branchAmp,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(ns_line L).herm,
    ((chain L).hx _).eq,(ram_line S).herm] at hh
  rw [← mul_assoc,← mul_assoc,mul_assoc _ _ (ramProj L S),mul_assoc ((chain L).X 0),
    (ram_line S).sq] at hh
  simp only [← mul_assoc] at hh
  rw [Matrix.trace_mul_cycle,← mul_assoc (nsVac L),← mul_assoc (nsVac L),
    (ns_line L).sq,Matrix.trace_mul_cycle,← mul_assoc ((chain L).X 0)] at hh
  rw [reflectX,show vac (flipped (chain L).rAnn S) = ramProj L S from rfl,hh,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (siteRate_nn S)]

lemma parity_site {z : ℂ} {S : Config L}
    (h : (chain L).parityOp * ramProj L S = z • ramProj L S)
    (hne : z ≠ -signB (nsBit L)) : siteRate S = 0 := by
  have hu : (chain L).parityOp * branchAmp S 0 =
      (-signB (nsBit L)) • branchAmp S 0 := by
    rw [branchAmp,← mul_assoc,← mul_assoc,ramProj,Wire.parity_project,
      mul_assoc _ _ ((chain L).X 0),Wire.parity_x,mul_neg,neg_mul]
    simp only [mul_assoc,ns_parity,Matrix.mul_smul,neg_smul]
  have hv : (chain L).parityOp * branchAmp S 0 = z • branchAmp S 0 := by
    rw [branchAmp,← mul_assoc,← mul_assoc,h,Matrix.smul_mul,Matrix.smul_mul]
  have hh := smul_eq_zero.mp (show (z - -signB (nsBit L)) • branchAmp S 0 = 0 by
    rw [sub_smul,← hv,hu,sub_self])
  simp [siteRate,hh.resolve_left (sub_ne_zero.mpr hne)]

lemma parity_pair (S : Config L) (hs : 0 ∉ S) :
    siteRate S = 0 ∨ siteRate (insert 0 S) = 0 := by
  obtain ⟨b,hb⟩ := ram_parity S
  by_cases h : signB b = -signB (nsBit L)
  · right
    apply parity_site (z := -signB b) _ (by rw [← h]; cases b <;> norm_num [signB])
    have ha := minus_adj (show (chain L).parityOpᴴ = (chain L).parityOp from ((chain L).hf _).eq)
      ((chain L).parity_r 0)
    have hh := congrArg Neg.neg ha
    rw [neg_neg] at hh
    rw [ramProj,(chain L).rAnn_car.create (one_dim L) hs,← mul_assoc,← mul_assoc,← hh,
      neg_mul,mul_assoc,show sector (chain L).rAnn S = ramProj L S from rfl,hb,Matrix.mul_smul,
      neg_mul,Matrix.smul_mul,neg_smul]
  exact Or.inl (parity_site hb h)

end Thermal
