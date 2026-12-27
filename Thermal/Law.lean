module

public import Thermal.Statement

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

structure Law (ι : Type) [Fintype ι] where
  w : ι → ℝ
  good : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Law
variable {ι : Type} [Fintype ι] (ρ : Law ι)

def avg (g : ι → ℝ) := ∑ i, ρ.w i * g i

lemma mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : ρ.avg f ≤ ρ.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (ρ.good i)

lemma congr {f g : ι → ℝ} (h : ∀ i, f i = g i) : ρ.avg f = ρ.avg g := congrArg _ (funext h)

@[simp] lemma const (c : ℝ) : ρ.avg (fun _ => c) = c := by
  rw [avg,← Finset.sum_mul,ρ.total,one_mul]

lemma bound {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : ρ.avg f ≤ c :=
  (ρ.mono h).trans_eq (ρ.const c)

lemma pos {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ ρ.avg f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ρ.good i) (h i)

lemma add (f g : ι → ℝ) : ρ.avg (fun i => f i + g i) = ρ.avg f + ρ.avg g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

lemma sub (f g : ι → ℝ) : ρ.avg (fun i => f i - g i) = ρ.avg f - ρ.avg g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

lemma mul (c : ℝ) (f : ι → ℝ) : ρ.avg (fun i => c * f i) = c * ρ.avg f := by
  simp [avg,Finset.mul_sum,mul_left_comm]

lemma mul' (f : ι → ℝ) (c : ℝ) : ρ.avg (fun i => f i * c) = ρ.avg f * c := by
  simp [avg,Finset.sum_mul,mul_assoc]

lemma sum {κ : Type} (s : Finset κ) (f : ι → κ → ℝ) :
    ρ.avg (fun i => ∑ k ∈ s, f i k) = ∑ k ∈ s, ρ.avg (fun i => f i k) := by
  simp only [avg,Finset.mul_sum]
  apply Finset.sum_comm

lemma abs_le (f : ι → ℝ) : |ρ.avg f| ≤ ρ.avg (fun i => |f i|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (ρ.good i)]

def ofWeights [Nonempty ι] (z : ι → ℝ) (h : ∀ i, 0 < z i) : Law ι where
  w i := z i / ∑ j, z j
  good i := div_nonneg (h i).le (Finset.sum_nonneg fun j _ => (h j).le)
  total := by rw [← Finset.sum_div,div_self (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty).ne']

lemma ratio [Nonempty ι] (z : ι → ℝ) (h : ∀ i, 0 < z i) (f : ι → ℝ) :
    (ofWeights z h).avg f = (∑ i, z i * f i) / ∑ j, z j := by
  simp only [ofWeights,avg,div_mul_eq_mul_div,Finset.sum_div]

end Law

end Thermal
