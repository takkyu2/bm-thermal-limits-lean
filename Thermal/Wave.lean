module

public import Thermal.Major

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
namespace Thermal

def phase (x : ℝ) := Complex.exp ((x:ℂ) * Complex.I)
def angle (L : ℕ) (x : ℝ) := Real.pi * x / L
def ω (L : ℕ) (x : ℝ) := phase (angle L x)

variable {L : ℕ}

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]
lemma phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp [phase,← Complex.exp_conj]
lemma phase_cast (x : ℝ) (n : ℕ) : phase x ^ n = phase (n*x) := by
  simp [phase,← Complex.exp_nat_mul,mul_assoc]
@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]
@[simp] lemma phase_pi : phase Real.pi = -1 := Complex.exp_pi_mul_I
@[simp] lemma phase_period : phase (2*Real.pi) = 1 := by
  simp [phase,Complex.exp_two_pi_mul_I]
lemma phase_one_iff (x : ℝ) : phase x = 1 ↔ ∃ n : ℤ, x = n * (2*Real.pi) := by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [← mul_assoc (n:ℂ),mul_left_inj' Complex.I_ne_zero]
  norm_cast

lemma phase_int (n : ℤ) : phase (n * (2*Real.pi)) = 1 := (phase_one_iff _).mpr ⟨n,rfl⟩
lemma phase_nat (n : ℕ) : phase (n * (2*Real.pi)) = 1 := by
  simpa using phase_int (n:ℤ)
lemma phase_ne (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _
@[simp] lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phase_trig (x : ℝ) : phase x = Real.cos x + (Real.sin x:ℂ) * Complex.I := by
  simp [phase,Complex.exp_mul_I]
lemma phase_sub (x : ℝ) :
    phase x - conj (phase x) = 2 * (Real.sin x:ℂ) * Complex.I := by
  rw [phase_trig]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

lemma ωadd (L : ℕ) (x y : ℝ) : ω L (x+y) = ω L x * ω L y := by
  simp [ω,angle,mul_add,add_div,phase_add]
lemma ωneg (L : ℕ) (x : ℝ) : ω L (-x) = conj (ω L x) := by
  simp [ω,angle,neg_div,phase_neg]
lemma ωsub (L : ℕ) (x y : ℝ) : ω L (x-y) = ω L x * conj (ω L y) := by
  rw [sub_eq_add_neg,ωadd,ωneg]
lemma ωpow (L : ℕ) (x : ℝ) (n : ℕ) : ω L x ^ n = ω L (n*x) := by
  unfold ω angle
  rw [phase_cast]
  congr 1
  ring
@[simp] lemma ωzero (L : ℕ) : ω L 0 = 1 := by simp [ω,angle]
@[simp] lemma ωnorm (L : ℕ) (x : ℝ) : ‖ω L x‖ = 1 := phase_norm _
lemma ωne (L : ℕ) (x : ℝ) : ω L x ≠ 0 := phase_ne _
@[simp] lemma ωunit (L : ℕ) (x : ℝ) : ω L x * conj (ω L x) = 1 := by
  rw [← ωsub,sub_self,ωzero]
@[simp] lemma ωunit' (L : ℕ) (x : ℝ) : conj (ω L x) * ω L x = 1 := by
  rw [mul_comm,ωunit]

variable [NeZero L]
lemma Lpos (L : ℕ) [NeZero L] : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
lemma ωend (L : ℕ) [NeZero L] : ω L L = -1 := by
  have hL := (Lpos L).ne'
  simp [ω,angle,hL]
lemma ωone (x : ℝ) : ω L x = 1 ↔ ∃ k : ℤ, x = k * (2*L:ℝ) := by
  have hL := (Lpos L).ne'
  rw [ω,phase_one_iff]
  refine exists_congr fun k => ?_
  rw [angle,div_eq_iff hL,show (k:ℝ) * (2*Real.pi) * L = Real.pi * (k * (2*L:ℝ)) by ring,
    mul_right_inj' Real.pi_ne_zero]
lemma ωne_one {x : ℝ} (hx : x ≠ 0) (ha : |x| < 2*(L:ℝ)) : ω L x ≠ 1 := by
  intro h
  obtain ⟨k,rfl⟩ := (ωone _).mp h
  have hk : (1:ℝ) ≤ |(k:ℝ)| := by
    norm_cast
    exact Int.one_le_abs (by rintro rfl; simp at hx)
  have hL := Lpos L
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2*L by positivity)] at ha
  nlinarith
lemma ωturn (x : ℝ) : ω L x ^ (2*L) = phase (x * (2*Real.pi)) := by
  rw [ω,phase_cast,angle]
  congr 1
  push_cast
  have hL := Lpos L
  field_simp

def ns (j : Fin L) : ℝ := j.val + 1/2
def ram (j : Fin L) : ℝ := j.val
omit [NeZero L] in
lemma ns_lo (j : Fin L) : 0 < ns j := by unfold ns; positivity
omit [NeZero L] in
lemma ns_hi (j : Fin L) : ns j < L := by
  have h : (j.val:ℝ) + 1 ≤ L := by exact_mod_cast j.isLt
  unfold ns; linarith
omit [NeZero L] in
lemma ram_hi (j : Fin L) : ram j < L := by unfold ram; exact_mod_cast j.isLt
omit [NeZero L] in
lemma ram_nn (j : Fin L) : 0 ≤ ram j := by unfold ram; positivity
lemma ram_pos {j : Fin L} (h : j ≠ 0) : 0 < ram j := by
  unfold ram
  exact_mod_cast Nat.pos_of_ne_zero (fun he => h (Fin.ext he))
lemma ωns (j : Fin L) : ω L (ns j) ^ (2*L) = -1 := by
  rw [ωturn,ns,add_mul,phase_add,phase_nat,show (1:ℝ)/2*(2*Real.pi) = Real.pi by ring,
    phase_pi,one_mul]
lemma ωram (j : Fin L) : ω L (ram j) ^ (2*L) = 1 := by rw [ωturn,ram,phase_nat]

omit [NeZero L] in
lemma major_geom (z : ℂ) (ht : z^(2*L) = 1) (hz : z ≠ 1) :
    ∑ m : Major L, z ^ m.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => z^n)]
  exact (mul_eq_zero.mp ((geom_sum_mul z (2*L)).trans (sub_eq_zero.mpr ht))).resolve_right
    (sub_ne_zero.mpr hz)

end Thermal
