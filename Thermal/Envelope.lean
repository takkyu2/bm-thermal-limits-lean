module

public import Thermal.PairKernel

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma gap_scaled :
    Tendsto (fun L : ℕ => (L:ℝ)*dGap L) atTop (𝓝 (2*Real.pi)) := by
  have ha : Tendsto (fun L : ℕ => arc L / 2) atTop (𝓝 0) := by
    have h := mesh_limit.const_mul (Real.pi/4)
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun n => by
      simp only [arc,mesh,div_eq_mul_inv,mul_inv_rev]; ring)
  have ht := (((Real.continuous_sinc.tendsto _).comp ha).div
    ((Real.continuous_cos.tendsto _).comp ha) (by simp)).const_mul (2*Real.pi)
  simp only [Real.cos_zero,Real.sinc_zero,div_one,mul_one,Function.comp_def] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  have : NeZero L := ⟨hL.ne'⟩
  rw [Pi.div_apply,dGap,Real.tan_eq_sin_div_cos,Real.sinc_of_ne_zero (half_pos (arc_pos L)).ne']
  have h₁ := Lpos L
  have h₂ := Real.pi_pos
  simp only [arc,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring_nf
  field_simp

lemma gap_limit : Tendsto dGap atTop (𝓝 0) := by
  have ht := mesh_limit.mul gap_scaled
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  have : (L:ℝ) ≠ 0 := by positivity
  rw [mesh,← mul_assoc,one_div,inv_mul_cancel₀ this,one_mul]

abbrev SizeParams := ℝ × ℝ × ℝ × ℝ
abbrev LevelParams := ℝ × ℝ × ProbabilityMeasure ShapePair
abbrev Params := ℝ × SizeParams × LevelParams

def sizeData (L : ℕ) : SizeParams := (baseFactor L,dGap L,L*dGap L,mesh L)
def sizeLimit (A : ℝ) : SizeParams := (2*Real.pi*A^4,0,2*Real.pi,0)
def levelData (n : ℕ) : LevelParams := ((n:ℝ)*halfCoeff n^2,mesh n,pairLaw n)
def levelLimit (m : ProbabilityMeasure ShapePair) : LevelParams := (1/Real.pi,0,m)

lemma size_tendsto {A : ℝ} (hA : Tendsto flatAmplitude atTop (𝓝 A)) :
    Tendsto sizeData atTop (𝓝 (sizeLimit A)) :=
  (base_limit hA).prodMk_nhds (gap_limit.prodMk_nhds (gap_scaled.prodMk_nhds mesh_limit))

lemma level_tendsto {m : ProbabilityMeasure ShapePair} (hm : Tendsto pairLaw atTop (𝓝 m)) :
    Tendsto levelData atTop (𝓝 (levelLimit m)) :=
  half_limit.prodMk_nhds (mesh_limit.prodMk_nhds hm)

def sample (f : ℝ → ℝ) (C : ℝ) (t : Params) (z : ShapePair) :=
  (pairSpeed t.1 z + t.2.1.2.2.1 * t.2.2.2.1) *
  f (t.2.1.2.1 + softEnergy t.1 z) * Real.exp (psi t.1 z + C * t.2.1.2.2.2)

def blockApprox (f : ℝ → ℝ) (C : ℝ) (t : Params) :=
  Real.pi/4 * t.2.1.1 * t.2.2.1 *
  ∫ z, sample f C t z ∂(t.2.2.2.2:Measure ShapePair)

lemma sample_cont {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ) :
    Continuous (Function.uncurry (sample f C)) := by
  let p : Params × ShapePair → ℝ × ShapePair := fun t => (t.1.1,t.2)
  have hp : Continuous p := by unfold p; fun_prop
  exact (((pairSpeed_cont.comp hp).add (by fun_prop)).mul
    (hf.comp (show Continuous (fun t : Params × ShapePair =>
      t.1.2.1.2.1 + softEnergy t.1.1 t.2) from
      Continuous.add (by fun_prop) (softEnergy_cont.comp hp)))).mul
    (((psi_cont.comp hp).add (by fun_prop)).rexp)

lemma blockApprox_cont {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ) :
    Continuous (blockApprox f C) :=
  Continuous.mul (by fun_prop) (int_both (sample f C) (sample_cont hf C)
    (m:=fun t : Params => t.2.2.2.2) (by fun_prop))

def coefficient (A : ℝ) := Real.pi/2 * A^4

def profile (A : ℝ) (f : ℝ → ℝ) (s : ℝ) (z : ShapePair) :=
  coefficient A * (pairSpeed s z * f (softEnergy s z) * Real.exp (psi s z))

lemma profile_cont (A : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (Function.uncurry (profile A f)) :=
  continuous_const.mul ((pairSpeed_cont.mul (hf.comp softEnergy_cont)).mul psi_cont.rexp)

lemma blockApprox_limit (f : ℝ → ℝ) (A C s : ℝ) (m : ProbabilityMeasure ShapePair) :
    blockApprox f C (s,sizeLimit A,levelLimit m) =
      ∫ z, profile A f s z ∂(m:Measure ShapePair) := by
  simp only [blockApprox,sample,sizeLimit,levelLimit,profile,mul_zero,add_zero,zero_add,
    integral_const_mul,coefficient]
  have hπ := Real.pi_ne_zero
  field_simp
  ring

lemma approx_bound {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ) {A : ℝ}
    (hA : Tendsto flatAmplitude atTop (𝓝 A)) {m : ProbabilityMeasure ShapePair}
    (hm : Tendsto pairLaw atTop (𝓝 m)) : ∃ B : ℝ, ∀ (s : ℝ), s ∈ scales →
      ∀ L n : ℕ, ‖blockApprox f C (s,sizeData L,levelData n)‖ ≤ B := by
  have hi : IsCompact scales := isCompact_Icc
  have hk := hi.prod ((size_tendsto hA).isCompact_insert_range.prod
    (level_tendsto hm).isCompact_insert_range)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (blockApprox_cont hf C).continuousOn
  exact ⟨B,fun s hs L n => hB _ ⟨hs,Or.inr ⟨L,rfl⟩,Or.inr ⟨n,rfl⟩⟩⟩

lemma approx_limit {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ) {A s : ℝ}
    (hA : Tendsto flatAmplitude atTop (𝓝 A)) {m : ProbabilityMeasure ShapePair}
    (hm : Tendsto pairLaw atTop (𝓝 m)) {L n : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hn : Tendsto n atTop atTop) (hs : Tendsto (fun j => (n j:ℝ)/L j) atTop (𝓝 s)) :
    Tendsto (fun j => blockApprox f C ((n j:ℝ)/L j,sizeData (L j),levelData (n j)))
      atTop (𝓝 (∫ z, profile A f s z ∂(m:Measure ShapePair))) := by
  rw [← blockApprox_limit f A C]
  exact ((blockApprox_cont hf C).tendsto _).comp
    (hs.prodMk_nhds (((size_tendsto hA).comp hL).prodMk_nhds ((level_tendsto hm).comp hn)))

end Thermal
