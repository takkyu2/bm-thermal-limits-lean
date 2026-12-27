module

public import Thermal.Force

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

open scoped Fin.CommRing
variable {L : ℕ} [NeZero L] {i j : Fin L} {l m : ℕ} {z : Label L}

def step (i : Fin L) (k : ℕ) := i + (k : Fin L)

@[simp] lemma step_zero (i : Fin L) : step i 0 = i := by simp [step]
lemma step_succ (i : Fin L) (k : ℕ) : step i (k+1) = step i k + 1 := by simp [step,add_assoc]
lemma step_add (i : Fin L) (k n : ℕ) : step i (k+n) = step (step i k) n := by
  simp [step,add_assoc]
lemma run_step_inj (i : Fin L) {k n : ℕ} (hk : k < L) (hn : n < L) (he : step i k = step i n) :
    k = n := by
  have ha : (k : Fin L) = (n : Fin L) := add_left_cancel he
  simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hn] using congrArg Fin.val ha

def segmentSites (i : Fin L) (l : ℕ) := (Finset.range l).image (fun k => step i (k+1))

lemma mem_arc {x : Fin L} : x ∈ segmentSites i l ↔ ∃ k < l, step i (k+1) = x := by
  simp [segmentSites]

lemma card_arc (i : Fin L) (hl : l < L) : (segmentSites i l).card = l := by
  have hi : Set.InjOn (fun k => step i (k+1)) (↑(Finset.range l) : Set ℕ) := by
    intro x hx y hy he
    change x ∈ Finset.range l at hx
    change y ∈ Finset.range l at hy
    simp only [Finset.mem_range] at hx hy
    exact Nat.succ.inj (run_step_inj i (by omega : x+1 < L) (by omega : y+1 < L) he)
  rw [segmentSites,Finset.card_image_of_injOn hi, Finset.card_range]

structure Run (z : Label L) (i : Fin L) (l : ℕ) : Prop where
  pos : 0 < l
  short : l < L
  left : bad z i = true
  right : bad z (step i (l+1)) = true
  good : ∀ k < l, bad z (step i (k+1)) = false

lemma Run.clear_arc (h : Run z i l) : clear z (segmentSites i l) := by
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_arc.mp hx
  exact h.good _ hk

lemma Run.same_len (h : Run z i l) (g : Run z i m) : l = m := by
  rcases lt_trichotomy l m with hl|hl|hl
  · exact absurd h.right (by rw [g.good l hl]; decide)
  · exact hl
  · exact absurd g.right (by rw [h.good m hl]; decide)

lemma Run.start (h : Run z i l) (g : Run z j m) {a b : ℕ} (ha : a < l) (hab : b ≤ a)
    (he : step i (a+1) = step j (b+1)) : i = j := by
  have hs : step i (a-b) = j := by
    rw [show a+1 = (a-b)+(b+1) by omega,step_add] at he
    exact add_right_cancel he
  by_cases ho : a-b = 0
  · rwa [ho,step_zero] at hs
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ho
  rw [hk] at hs
  have hf := h.good k (by omega)
  rw [hs,g.left] at hf
  contradiction

lemma Run.unique (h : Run z i l) (g : Run z j m) {x : Fin L}
    (hx : x ∈ segmentSites i l) (hy : x ∈ segmentSites j m) : (i,l) = (j,m) := by
  obtain ⟨a,ha,rfl⟩ := mem_arc.mp hx
  obtain ⟨b,hb,he⟩ := mem_arc.mp hy
  have hi : i = j := by
    rcases le_total b a with hh|hh
    · exact h.start g ha hh he.symm
    · exact (g.start h hb hh he).symm
  subst j
  rw [h.same_len g]

omit [NeZero L] in
lemma has_cut (h : ¬clear z Finset.univ) : ∃ x, bad z x = true := by
  simpa [clear] using h

lemma has_run (h : ¬clear z Finset.univ) (x : Fin L) (hx : bad z x = false) :
    ∃ i l, Run z i l ∧ x ∈ segmentSites i l := by
  have he : ∃ n : ℕ, bad z (x - (n:Fin L)) = true := by
    obtain ⟨y,hy⟩ := has_cut h
    refine ⟨(x-y).val,?_⟩
    have hv : ((x-y).val : Fin L) = x-y := Fin.ext (by simp)
    rw [hv,sub_sub_cancel,hy]
  let d := Nat.find he
  have hd : bad z (x - (d:Fin L)) = true := Nat.find_spec he
  have hp : 0 < d := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,sub_zero,hx] at hd
    contradiction
  let i := x - (d:Fin L)
  have he' : ∃ n : ℕ, bad z (step i (n+1)) = true := by
    refine ⟨L-1,?_⟩
    rw [Nat.sub_add_cancel ((NeZero.one_le : 1 ≤ L)),step,Fin.natCast_self,add_zero]
    exact hd
  let l := Nat.find he'
  have hr : bad z (step i (l+1)) = true := Nat.find_spec he'
  have hl : l < L := by
    have hh : l ≤ L-1 := Nat.find_min' he' (show bad z (step i (L-1+1)) = true by
      rw [Nat.sub_add_cancel ((NeZero.one_le : 1 ≤ L)),step,Fin.natCast_self,add_zero]; exact hd)
    have := (NeZero.one_le : 1 ≤ L)
    omega
  have hd' : d ≤ l := by
    by_contra! hh
    have hx' : x - ((d-(l+1) : ℕ) : Fin L) = step i (l+1) := by
      rw [Nat.cast_sub (by omega),step]
      unfold i
      abel
    have hb := Nat.find_min he (show d-(l+1) < d by omega)
    rw [hx'] at hb
    exact hb hr
  have hg (k : ℕ) (hk : k < l) : bad z (step i (k+1)) = false := by
    simpa using Nat.find_min he' hk
  refine ⟨i,l,⟨by omega,hl,hd,hr,hg⟩,mem_arc.mpr ⟨d-1,by omega,?_⟩⟩
  rw [Nat.sub_add_cancel hp,step]
  exact sub_add_cancel _ _

open scoped Classical in
def runs (z : Label L) : Finset (Fin L × ℕ) :=
  (Finset.univ ×ˢ Finset.range L).filter fun r => Run z r.1 r.2

lemma mem_runs {r : Fin L × ℕ} : r ∈ runs z ↔ Run z r.1 r.2 := by
  simp only [runs,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨h.short,h⟩⟩

end Thermal
