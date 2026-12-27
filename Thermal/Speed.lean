module

public import Thermal.PartFactor

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def waveSpeed (s : ℝ) (x : SiteShape) := 4*Real.pi * Real.sinc (Real.pi*s*x.2.val)
def waveDeriv (s : ℝ) (x : SiteShape) := 4*Real.pi * Real.cos (Real.pi*s*x.2.val)
def speed (s : ℝ) (p : Shape) := ∫ x, waveSpeed s x ∂(p.prob:Measure SiteShape)
def velocity (s : ℝ) (p : Shape) := ∫ x, waveDeriv s x ∂(p.prob:Measure SiteShape)
def pairSpeed (s : ℝ) (z : ShapePair) := speed s z.1 + speed s z.2
def pairVel (s : ℝ) (z : ShapePair) := velocity s z.1 + velocity s z.2
def softEnergy (s : ℝ) (z : ShapePair) := s * pairSpeed s z

@[fun_prop] lemma waveSpeed_cont : Continuous (Function.uncurry waveSpeed) := by
  have := Real.continuous_sinc
  unfold Function.uncurry waveSpeed
  fun_prop
@[fun_prop] lemma waveDeriv_cont : Continuous (Function.uncurry waveDeriv) := by
  unfold Function.uncurry waveDeriv; fun_prop

lemma speed_cont : Continuous (Function.uncurry speed) := by
  exact int_both (fun z : ℝ × Shape => waveSpeed z.1) (waveSpeed_cont.comp
    (f:=fun p : (ℝ × Shape) × SiteShape => (p.1.1,p.2)) (by fun_prop))
    (prob_cont.comp continuous_snd)
lemma velocity_cont : Continuous (Function.uncurry velocity) := by
  exact int_both (fun z : ℝ × Shape => waveDeriv z.1) (waveDeriv_cont.comp
    (f:=fun p : (ℝ × Shape) × SiteShape => (p.1.1,p.2)) (by fun_prop))
    (prob_cont.comp continuous_snd)

lemma pairSpeed_cont : Continuous (Function.uncurry pairSpeed) :=
  (speed_cont.comp (f:=fun z : ℝ × ShapePair => (z.1,z.2.1)) (by fun_prop)).add
    (speed_cont.comp (f:=fun z : ℝ × ShapePair => (z.1,z.2.2)) (by fun_prop))
lemma pairVel_cont : Continuous (Function.uncurry pairVel) :=
  (velocity_cont.comp (f:=fun z : ℝ × ShapePair => (z.1,z.2.1)) (by fun_prop)).add
    (velocity_cont.comp (f:=fun z : ℝ × ShapePair => (z.1,z.2.2)) (by fun_prop))
lemma softEnergy_cont : Continuous (Function.uncurry softEnergy) := continuous_fst.mul pairSpeed_cont

lemma waveSpeed_eq (s : ℝ) (x : SiteShape) :
    s * (x.2.val * waveSpeed s x) = 4*Real.sin (Real.pi*s*x.2.val) := by
  by_cases h : Real.pi*s*x.2.val = 0
  · rw [waveSpeed,h,Real.sinc_zero,Real.sin_zero]
    linear_combination 4*h
  rw [waveSpeed,Real.sinc_of_ne_zero h]
  have h' : s * x.2.val ≠ 0 := by rw [mul_assoc] at h; exact right_ne_zero_of_mul h
  have hs := left_ne_zero_of_mul h'
  have ht := right_ne_zero_of_mul h'
  field_simp

lemma speed_fin {n : ℕ} {p : Colored} (hp : degree p = n) (hn : 0 < n) (L : ℕ) :
    ((n:ℝ)/L)*speed ((n:ℝ)/L) (shapeAt n p) = sideEnergy L p := by
  rw [speed,shape_int hp hn,sideEnergy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [partEnergy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hv := unitPart_val ((member_le hi).trans_eq hp)
  have he := waveSpeed_eq ((n:ℝ)/L) (c,unitPart n i)
  simp only [hv] at he
  rw [he,Wire.disp,angle,show Real.pi * ((n:ℝ)/L) * ((i:ℝ)/n) = Real.pi * i/L by
    have hx : (n:ℝ) ≠ 0 := by positivity
    field_simp]

lemma energy_fin {L n : ℕ} [NeZero L] {p q : Colored}
    (hp : p ∈ level n) (hq : q ∈ level n) (hn : 0 < n) (hl : 2*n < L) :
    omegaR (joined L p q) = dGap L +
      softEnergy ((n:ℝ)/L) (shapeAt n p,shapeAt n q) := by
  rw [joined_energy (level_short hp hl) (level_short hq hl),softEnergy,pairSpeed,mul_add]
  simp only [speed_fin (level_iff.mp hp).2 hn,speed_fin (level_iff.mp hq).2 hn]

lemma speed_zero (z : ShapePair) : pairSpeed 0 z = 8*Real.pi := by
  simp [pairSpeed,speed,waveSpeed]
  ring

lemma vel_zero (z : ShapePair) : pairVel 0 z = 8*Real.pi := by
  simp [pairVel,velocity,waveDeriv]
  ring

end Thermal
