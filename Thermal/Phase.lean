module

public import Thermal.Basic
public import Thermal.Edge
public import Thermal.Rearrange
public import Thermal.Words

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

set_option synthInstance.maxSize 20000

variable {L : ℕ} [NeZero L]

lemma torus_per_row (μ β : ℝ) (f : ℝ → ℝ) :
    (torusM μ L).opt β f = L * (rowM μ L).opt β f := by
  simp only [torusM,Table.sum_opt,Table.copies_opt,Table.dark_opt,mul_zero,add_zero]

lemma per_row (μ : ℝ) {β : ℝ} (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s =
      (rowM μ (n+3)).opt β (s.indicator 1) / ((n+3:ℕ) : ℝ) := by
  unfold opticalM
  dsimp only
  rw [mass_scale _ _ (by positivity), Table.light_mass _ hb,torus_per_row]
  field_simp

lemma twist_zero (μ : ℝ) (a : Cuts L) : twist μ a 0 = ringH μ a := by
  ext x y
  simp [twist,scalarP]

def rot {ι : Type} [DecidableEq ι] (g : ι → ℝ) : Op ι :=
  Matrix.diagonal (fun i => Complex.exp (Complex.I * (g i:ℂ)))

lemma rot_star {ι : Type} [DecidableEq ι] (g : ι → ℝ) :
    (rot g)ᴴ = rot (-g) := by
  ext i j
  by_cases h : i = j <;>
    simp [rot,Matrix.conjTranspose_apply,h,← Complex.exp_conj,eq_comm]

lemma rot_add {ι : Type} [DecidableEq ι] [Fintype ι] (g k : ι → ℝ) :
    rot g * rot k = rot (g+k) := by
  rw [rot,rot,Matrix.diagonal_mul_diagonal]
  simp [rot,mul_add,Complex.exp_add]

lemma rot_zero {ι : Type} [DecidableEq ι] : rot (0 : ι → ℝ) = 1 := by
  simp [rot,Matrix.diagonal_one]

lemma twist_eq (μ : ℝ) (a : Cuts L) (θ : Fin L → ℝ) :
    let U := rot (scalarP a θ)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ twist μ a θ = U * ringH μ a * Uᴴ := by
  dsimp only
  rw [rot_star,rot_add,rot_add,neg_add_cancel,add_neg_cancel,rot_zero]
  refine ⟨rfl,rfl,?_⟩
  ext i j
  simp only [rot,Matrix.mul_diagonal,Matrix.diagonal_mul,twist,Matrix.of_apply,Pi.neg_apply,
    Complex.ofReal_neg,mul_neg,sub_eq_add_neg,mul_add,Complex.exp_add]
  ring

lemma twist_frame (μ : ℝ) (a : Cuts L) (θ : Fin L → ℝ) :
    Frame (twist μ a θ) (modes (ringH μ a)).1
      (rot (scalarP a θ) * (modes (ringH μ a)).2) := by
  have t := twist_eq μ a θ
  have h := frame_modes (ringH_herm μ a)
  constructor
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (rot _)ᴴ,t.1,
      Matrix.one_mul,h.left]
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (modes _).2,
      h.right,Matrix.one_mul,t.2.1]
  · rw [Matrix.conjTranspose_mul,t.2.2, Matrix.mul_assoc _ _ (_ * _ * _),
      ← Matrix.mul_assoc (rot _)ᴴ,← Matrix.mul_assoc (rot _)ᴴ,t.1,Matrix.one_mul,
      Matrix.mul_assoc _ _ (_ * _), Matrix.mul_assoc,← Matrix.mul_assoc (rot _)ᴴ,t.1,Matrix.one_mul,
      ← Matrix.mul_assoc,h.diag]

lemma twist_partition (μ β : ℝ) (a : Cuts L) (θ : Fin L → ℝ) :
    Z β (modes (twist μ a θ)).1 = Z β (modes (ringH μ a)).1 := by
  have h : (twist μ a θ).IsHermitian := by
    rw [(twist_eq μ a θ).2.2,Matrix.IsHermitian,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul,(ringH_herm μ a).eq,
      Matrix.mul_assoc]
  exact ((frame_modes h).change (twist_frame μ a θ)).partition β

omit [NeZero L] in
lemma phase_jump (a : Cuts L) (θ : Fin L → ℝ) (i : Fin L) (c : Color) (x : Row L)
    (h : a i = false) :
    scalarP a θ (toggle i c x) - scalarP a θ x = θ i * -sg (parity (x i)) := by
  unfold scalarP
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [← mul_sub]
    simp [toggle,h,right_jump]
  · intro j _ he
    simp [toggle,he]
  · simp

def phaseSlope (μ : ℝ) (a : Cuts L) (t : ℝ) (x y : Row L) : ℂ :=
  let d := scalarP a 1 y - scalarP a 1 x
  Complex.exp (-Complex.I * (t:ℂ) * d) * (-Complex.I * d) * ringH μ a x y

lemma twist_first (μ : ℝ) (a : Cuts L) (x y : Row L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => twist μ a (s • (1 : Fin L → ℝ)) x y) (phaseSlope μ a t x y) t := by
  have he (s : ℝ) (x : Row L) : scalarP a (s • 1) x = s * scalarP a 1 x := by
    simp [scalarP, Finset.mul_sum]
  have fun_eq : (fun s : ℝ => twist μ a (s • (1 : Fin L → ℝ)) x y) =
      fun s : ℝ => Complex.exp (-Complex.I * (s:ℂ) * (↑(scalarP a 1 y - scalarP a 1 x : ℝ))) *
        ringH μ a x y := by
    funext s
    simp only [twist,Matrix.of_apply,he,Complex.ofReal_mul,Complex.ofReal_sub]
    ring_nf
  rw [fun_eq]
  exact (Words.exp_slope _ _).mul_const _

lemma twist_J (μ : ℝ) (a : Cuts L) (x y : Row L) :
    HasDerivAt (fun s : ℝ => twist μ a (s • (1 : Fin L → ℝ)) x y)
      (-(Complex.I • comm (ringH μ a) (ringP a)) x y) 0 := by
  convert twist_first μ a x y 0 using 1
  simp [phaseSlope,comm,ringP,energy,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

lemma twist_K (μ : ℝ) (a : Cuts L) (x y : Row L) :
    HasDerivAt (fun t => phaseSlope μ a t x y)
      (comm (ringP a) (comm (ringH μ a) (ringP a)) x y) (0 : ℝ) := by
  let d := scalarP a 1 y - scalarP a 1 x
  have he : comm (ringP a) (comm (ringH μ a) (ringP a)) x y =
      Complex.exp (-Complex.I * ((0:ℝ):ℂ) * d) * (-Complex.I * d) *
        (-Complex.I * d) * ringH μ a x y := by
    simp only [comm,ringP,energy,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,d,
      Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,Complex.ofReal_sub]
    ring_nf
    simp [Complex.I_sq,sub_eq_add_neg]
  rw [he]
  exact ((Words.exp_slope d 0).mul_const (-Complex.I * d)).mul_const (ringH μ a x y)

lemma phaseStatic (μ β : ℝ) (θ : Fields L) :
    staticFree μ β θ = staticFree μ β (0 : Fields L) ∧ stiffness μ β θ = 0 := by
  have h (ξ : Fields L) : staticFree μ β ξ = staticFree μ β (0 : Fields L) := by
    simp only [staticFree,twist_partition]
  refine ⟨h θ,?_⟩
  simp only [stiffness, show (fun t : ℝ => staticFree μ β (t • θ)) =
    (fun _ => staticFree μ β (0 : Fields L)) from funext fun _ => h _]
  simp

lemma phaseResponse (μ : ℝ) (a : Cuts L) (x y : Row L) :
    twistSlope μ a x y 0 = -(Complex.I • comm (ringH μ a) (ringP a)) x y ∧
    HasDerivAt (twistSlope μ a x y) (comm (ringP a) (comm (ringH μ a) (ringP a)) x y) (0 : ℝ) := by
  have he : twistSlope μ a x y = fun t => phaseSlope μ a t x y :=
    funext fun t => (twist_first μ a x y t).deriv
  exact ⟨(twist_J μ a x y).deriv,he.symm ▸ twist_K μ a x y⟩

end Thermal
