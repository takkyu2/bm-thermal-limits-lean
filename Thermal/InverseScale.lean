module

public import Thermal.Profile

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

lemma soft_mono (z : ShapePair) : StrictMonoOn (fun t => softEnergy t z) scales := by
  have hc : Continuous (fun t => softEnergy t z) :=
    softEnergy_cont.comp (continuous_id'.prodMk continuous_const)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
  intro t ht
  rw [(soft_hasDeriv t z).deriv]
  exact lt_of_lt_of_le (by positivity) (pair_floor (interior_subset ht) z).1

def clipOne (x : ℝ) := max 0 (min x 1)
lemma clip_one (x : ℝ) : clipOne x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

@[simp] lemma soft_zero (z : ShapePair) : softEnergy 0 z = 0 := by simp [softEnergy]

lemma inverse_exists (x : ℝ) (z : ShapePair) : ∃ t ∈ scales, softEnergy t z = clipOne x := by
  have hc : Continuous (fun t => softEnergy t z) :=
    softEnergy_cont.comp (continuous_id'.prodMk continuous_const)
  exact intermediate_value_Icc (show (0:ℝ) ≤ 1/8 by norm_num) hc.continuousOn
    (show clipOne x ∈ Icc (softEnergy 0 z) (softEnergy (1/8) z) from
      ⟨by rw [soft_zero];exact (clip_one x).1,(clip_one x).2.trans (soft_ceiling z).le⟩)

def inverseScale (x : ℝ) (z : ShapePair) := (inverse_exists x z).choose

lemma inverse_mem (x : ℝ) (z : ShapePair) : inverseScale x z ∈ scales :=
  (inverse_exists x z).choose_spec.1

lemma soft_inverse (x : ℝ) (z : ShapePair) : softEnergy (inverseScale x z) z = clipOne x :=
  (inverse_exists x z).choose_spec.2

lemma inverse_soft {s : ℝ} (hs : s ∈ scales) (z : ShapePair) (hx : softEnergy s z ≤ 1) :
    inverseScale (softEnergy s z) z = s := by
  have h₀ : 0 ≤ softEnergy s z := by
    rw [← soft_zero z]
    exact (soft_mono z).monotoneOn (by norm_num [scales]) hs hs.1
  exact (soft_mono z).injOn (inverse_mem _ _) hs
    (by rw [soft_inverse,clipOne,min_eq_left hx,max_eq_right h₀])

@[simp] lemma inverse_zero (z : ShapePair) : inverseScale 0 z = 0 := by
  simpa only [soft_zero] using inverse_soft (s:=0) (by norm_num [scales]) z (by simp)

lemma inverse_cont : Continuous (Function.uncurry inverseScale) := by
  let : CompactSpace scales := by unfold scales; infer_instance
  let E : scales × ShapePair → ℝ × ShapePair := fun w => (softEnergy w.1.val w.2,w.2)
  have hc : Continuous E := (softEnergy_cont.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).prodMk continuous_snd
  have hi : Function.Injective E := by
    rintro ⟨s,z⟩ ⟨t,w⟩ h
    obtain ⟨he,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext ((soft_mono z).injOn s.property t.property he)) rfl
  let g : ℝ × ShapePair → scales × ShapePair :=
    fun p => (⟨inverseScale p.1 p.2,inverse_mem p.1 p.2⟩,p.2)
  have hg : Continuous g := by
    rw [(hc.isClosedEmbedding hi).isEmbedding.continuous_iff]
    have eq : E ∘ g = fun p => (clipOne p.1,p.2) := by
      ext1 p
      simp [E,g,soft_inverse]
    rw [eq]; unfold clipOne; fun_prop
  exact continuous_subtype_val.comp (continuous_fst.comp hg)

end Thermal
