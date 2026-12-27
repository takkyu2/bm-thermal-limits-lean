module

public import Thermal.Statement

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix
namespace Thermal

def tiles (p L : ℕ) := (L+1)/(p+1)
abbrev Grid (p L : ℕ) := Fin (tiles p L) × Fin (tiles p L)

def packAxis {p L : ℕ} (i : Fin (tiles p L)) (a : Fin (p+1)) : Fin (L+1) :=
  ⟨i.val * (p+1) + a.val, by
    have h : (i.val+1)*(p+1) ≤ L+1 :=
      (Nat.mul_le_mul_right (p+1) i.isLt).trans (Nat.div_mul_le_self _ _)
    rw [Nat.add_mul,one_mul] at h
    omega⟩

lemma packAxis_inj {p L : ℕ} {i j : Fin (tiles p L)} {a b : Fin (p+1)}
    (h : packAxis (L := L) i a = packAxis j b) : i = j ∧ a = b := by
  have hh : i.val*(p+1)+a.val = j.val*(p+1)+b.val := congrArg Fin.val h
  have hij : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt|he|hlt
    · have h1 := Nat.mul_le_mul_right (p+1) (show i.val+1 ≤ j.val from hlt)
      rw [Nat.add_mul,one_mul] at h1
      omega
    · exact he
    · have h1 := Nat.mul_le_mul_right (p+1) (show j.val+1 ≤ i.val from hlt)
      rw [Nat.add_mul,one_mul] at h1
      omega
  subst j
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel hh)⟩

def packedAt {p L : ℕ} (i : Grid p L) : Cells (p,p) ↪ Cells (L,L) :=
  ⟨fun a => (packAxis (L := L) i.1 a.1,packAxis (L := L) i.2 a.2), by
    intro a b h
    exact Prod.ext (packAxis_inj (congrArg Prod.fst h)).2 (packAxis_inj (congrArg Prod.snd h)).2⟩

lemma packed_translate {p L : ℕ} (i : Grid p L) : Translate (packedAt i) :=
  ⟨i.1.val*(p+1),i.2.val*(p+1),fun _ => ⟨rfl,rfl⟩⟩

lemma packed_disjoint {p L : ℕ} {i j : Grid p L} (h : i ≠ j)
    (a b : Cells (p,p)) : packedAt i a ≠ packedAt j b := by
  intro he
  exact h (Prod.ext (packAxis_inj (congrArg Prod.fst he)).1 (packAxis_inj (congrArg Prod.snd he)).1)

lemma packed_area {p L : ℕ} (h : p ≤ L) :
    (Fintype.card (Cells (L,L)) : ℝ) ≤ (2*((p:ℝ)+1))^2 * Fintype.card (Grid p L) := by
  have ht : 1 ≤ tiles p L := (Nat.le_div_iff_mul_le (by omega : 0 < p+1)).mpr (by omega)
  have hlt : L+1 < (tiles p L+1)*(p+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < p+1)).mp (Nat.lt_succ_self _)
  have hv : L+1 ≤ 2*(p+1)*tiles p L := by
    apply hlt.le.trans
    rw [mul_right_comm 2 _ _,mul_assoc 2,← mul_assoc 2]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [Cells,Grid,Fintype.card_prod,Fintype.card_fin]
  have he : ((L+1)*(L+1)) ≤ (2*(p+1))^2 * (tiles p L * tiles p L) := by
    rw [sq, mul_mul_mul_comm]
    exact Nat.mul_le_mul hv hv
  exact_mod_cast he

end Thermal
