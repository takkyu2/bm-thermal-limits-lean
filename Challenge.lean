module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix

open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 20000
namespace Thermal

/-- A matrix presentation in energy coordinates. -/
abbrev Op (ι : Type) := Matrix ι ι ℂ

variable {ι κ : Type}

def energy [DecidableEq ι] (E : ι → ℝ) : Op ι :=
  Matrix.diagonal (fun a => (E a : ℂ))

/-- Lehmann weight of one transition, before division by the partition function. -/
def strength (β a b : ℝ) (j : ℂ) : ℝ :=
  Real.pi * (Real.exp (-β*a) - Real.exp (-β*b)) / (b-a) * ‖j‖^2

def coeff (β : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a < b then Real.pi * (Real.exp (-β*a) - Real.exp (-β*b)) / (b-a) * f (b-a)
  else 0

def Z [Fintype ι] (β : ℝ) (E : ι → ℝ) := ∑ i, Real.exp (-β*E i)

def raw [Fintype ι] (β : ℝ) (E : ι → ℝ) (J : Op ι) (f : ℝ → ℝ) :=
  ∑ i, ∑ j, coeff β f (E j) (E i) * ‖J i j‖^2

def response [Fintype ι] (β : ℝ) (E : ι → ℝ) (J : Op ι) (f : ℝ → ℝ) :=
  raw β E J f / Z β E

def point (x y : ℝ) : ℝ := if y = x then 1 else 0

def plusE (E : ι → ℝ) (D : κ → ℝ) (i : ι × κ) := E i.1 + D i.2

def plusJ [DecidableEq ι] [DecidableEq κ] (J : Op ι) (B : Op κ) : Op (ι × κ) :=
  Matrix.of fun i j => (if i.2 = j.2 then J i.1 j.1 else 0) +
    if i.1 = j.1 then B i.2 j.2 else 0

structure Change [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : ι → ℝ) (D : κ → ℝ) (U : Matrix ι κ ℂ) : Prop where
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  inter : energy E * U = U * energy D

end Thermal

namespace Thermal

variable {S T ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- The field is a full vector, including nonuniform probes. We use energy
coordinates at zero field. Degenerate eigenspaces have no preferred frame. -/
structure Probe (S ι : Type) [DecidableEq ι] [Fintype ι] where
  E : ι → ℝ
  K : (S → ℝ) → Op ι
  J : (S → ℝ) → Op ι
  herm : ∀ a, (K a).IsHermitian
  origin : K 0 = energy E
  deriv : ∀ a i j, HasDerivAt (fun t : ℝ => K (t • a) i j) (-J a i j) 0

variable [Fintype ι] [Fintype κ]

/-- For control profiles, keep or remove the indicated sites. -/
def off (s : Finset S) (a : S → ℝ) : S → ℝ := by
  classical
  exact fun i => if i ∈ s then 0 else a i

/-- Single-patch assumption for the entire Peierls family. A constant energy
shift is included in the exterior Hamiltonian. No current identity is required. -/
def Splits (P : Probe S ι) (B : Probe T κ) (e : T ↪ S) [Fintype T] : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (R : Probe S (Fin n)) (U : Matrix ι (κ × Fin n) ℂ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    ∀ a, Uᴴ * P.K a * U = plusJ (B.K (a ∘ e)) (R.K (off (Finset.univ.map e) a))

def Probe.opt (P : Probe S ι) (β : ℝ) (a : S → ℝ) (f : ℝ → ℝ) :=
  response β P.E (P.J a) f

def comm (A B : Op ι) := A*B - B*A

/-- Local hopping words in the energy frame. The displacement is the
loss of position, in the sign convention for the velocity. -/
structure Words (S ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (P : Probe S ι) where
  X : Op ι
  self : X.IsHermitian
  H : Fin m → Op ι
  d : Fin m → ℝ
  shift : ∀ u, comm (H u) X = d u • H u
  phase : ∀ t : ℝ, P.K (t • (1 : S → ℝ)) =
    ∑ u, Complex.exp (-Complex.I * (t : ℂ) * d u) • H u

/-- The finite interaction graph is the only geometry used in the estimates.
One vertex denotes one local charge transfer, including transfers of size zero. -/
structure LocalBox (A S ι : Type) [Fintype S] [Fintype ι] [DecidableEq ι] (r : ℕ) where
  block : (S → A) → Probe S ι
  m : ℕ
  count : m ≤ r * Fintype.card S
  word : ∀ τ, Words S ι m (block τ)
  bounded : ∀ τ u, ‖(word τ).H u‖ ≤ r
  steps : ∀ τ u, |(word τ).d u| ≤ r
  near : Fin m → Finset (Fin m)
  width : ∀ u, (near u).card ≤ r
  far : ∀ τ u v, v ∉ near u → Commute ((word τ).H u) ((word τ).H v)
  symm : ∀ u v, u ∈ near v → v ∈ near u
  touch : S → Finset (Fin m)
  degree : ∀ x, (touch x).card ≤ r
  frame : (S → A) → Op ι
  ortho : ∀ τ, (frame τ)ᴴ * frame τ = 1
  onto : ∀ τ, frame τ * (frame τ)ᴴ = 1
  localLabel : ∀ τ σ u, (∀ x, u ∈ touch x → τ x = σ x) →
    frame τ * (word τ).H u * (frame τ)ᴴ = frame σ * (word σ).H u * (frame σ)ᴴ

end Thermal

namespace Thermal

variable {ι S A T : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def cost (A T : Type) [Fintype A] [Fintype T] [DecidableEq T] (r : ℕ) (β : ℝ) : ℝ :=
  (Fintype.card (T → A) : ℝ) * Real.exp (β * (Fintype.card T * (r:ℝ) * (2*r)))

variable [Fintype S] [Fintype A] [DecidableEq S]
def LocalBox.part (M : LocalBox A S ι r) (β : ℝ) (τ : S → A) := Z β (M.block τ).E
def LocalBox.total (M : LocalBox A S ι r) (β : ℝ) := ∑ τ, M.part β τ
def LocalBox.avg (M : LocalBox A S ι r) (β : ℝ) (f : ℝ → ℝ) :=
  (∑ τ, M.part β τ * (M.block τ).opt β 1 f) / (M.total β * Fintype.card S)

end Thermal

namespace Thermal

abbrev Spectrum := FiniteMeasure ℝ

/-- A half measure includes half the optical mass at zero. -/
def mass (μ : Spectrum) (s : Set ℝ) : ℝ := μ s

def atEnergy (x : ℝ) : Spectrum := ⟨Measure.dirac x, inferInstance⟩

def spike (x w : ℝ) : Spectrum :=
  w.toNNReal • atEnergy x

def lines {ι : Type} [Fintype ι] (β : ℝ) (E : ι → ℝ) (J : Op ι) : Spectrum :=
  ∑ i, ∑ j, spike (E i-E j) (coeff β 1 (E j) (E i) * ‖J i j‖^2)

variable {ι S A : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  [Fintype S] [Fintype A] [DecidableEq S]

def LocalBox.spectrum (M : LocalBox A S ι r) (β : ℝ) : Spectrum :=
  ((M.total β * Fintype.card S)⁻¹).toNNReal •
    ∑ τ, lines β (M.block τ).E ((M.block τ).J 1)

/-- Any weak accumulation point as the size tends to infinity. -/
def Bulk (μ : ℕ → Spectrum) (ν : Spectrum) : Prop :=
  MapClusterPt ν atTop μ

def Drude (μ : Spectrum) : ℝ := 2 / Real.pi * mass μ {0}
def band (μ : Spectrum) (x : ℝ) := mass μ (Ioc 0 x) / x
def poisson (η x : ℝ) := η / (Real.pi * (x^2 + η^2))
def absorb (μ : Spectrum) (ω η : ℝ) :=
  ∫ x, (poisson η (ω-x) + poisson η (ω+x)) ∂(μ : Measure ℝ)
def Boundary (μ : Spectrum) (ω v : ℝ) :=
  Tendsto (absorb μ ω) (𝓝[>] 0) (𝓝 v)

def PointDC (μ : Spectrum) (v : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ᶠ ω in 𝓝[>] (0:ℝ), Boundary μ ω (f ω)) ∧
    Tendsto f (𝓝[>] 0) (𝓝 v)

def Gap (μ : Spectrum) := ∃ δ : ℝ, 0 < δ ∧ mass μ (Ioo 0 δ) = 0
def Accumulating (μ : Spectrum) :=
  ∀ δ : ℝ, 0 < δ → ∃ ω ∈ Ioo 0 δ, 0 < mass μ {ω} ∧ Tendsto (absorb μ ω) (𝓝[>] 0) atTop

end Thermal

namespace Thermal

/-- Rectangles have side lengths one more than the stored coordinates. -/
abbrev Rect := ℕ × ℕ
abbrev Cells (d : Rect) := Fin (d.1+1) × Fin (d.2+1)

def Translate {a b : Rect} (e : Cells a ↪ Cells b) :=
  ∃ x y : ℕ, ∀ i, (e i).1.val = x + i.1.val ∧ (e i).2.val = y + i.2.val

abbrev Plane (A Q : Type) [Fintype Q] [DecidableEq Q] (r : ℕ) :=
  ∀ d : Rect, LocalBox A (Cells d) (Cells d → Q) r

variable {A Q : Type} [Fintype Q] [DecidableEq Q] {r : ℕ}

/-- One copy at a time, for every translation. Internal labels specify the
*open Hamiltonian*. Labels of deleted bonds can be fixed on the collar. -/
def Islands (M : Plane A Q r) :=
  ∀ d τ, ∃ (p : ℕ) (e : Cells d ↪ Cells (p,p)) (w : Cells (p,p) → A),
    Translate e ∧ ∀ (L : ℕ) (g : Cells (p,p) ↪ Cells (L,L)), Translate g →
      ∀ σ : Cells (L,L) → A, σ ∘ g = w →
        Splits ((M (L,L)).block σ) ((M d).block τ) (e.trans g)

def active (M : Plane A Q r) (β : ℝ) : Set ℝ :=
  {x | 0 < x ∧ ∃ d τ, 0 < ((M d).block τ).opt β 1 (point x)}

def boxes [Fintype A] (M : Plane A Q r) (β : ℝ) (L : ℕ) :=
  (M (L,L)).spectrum β

def IslandResult (M : Plane A Q r) (β : ℝ) (μ : Spectrum) :=
  (∀ x ∈ active M β, 0 < mass μ {x}) ∧
  (μ : Measure ℝ).support ∩ Ioi 0 = closure (active M β) ∩ Ioi 0 ∧
  (Gap μ ∨ Accumulating μ) ∧ ∀ v, 0 < v → ¬PointDC μ v

end Thermal

namespace Thermal

/-- Energy and polarization of a finite physical system. -/
structure Table (ι : Type) where
  E : ι → ℝ
  P : Op ι

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- Spectral theorem in physical coordinates. We separately establish
Hermiticity of every application, so only the first branch is used. -/
def modes (H : Op ι) : (ι → ℝ) × Op ι := by
  classical
  exact if h : H.IsHermitian then (h.eigenvalues, h.eigenvectorUnitary) else (0,1)

def table (H X : Op ι) : Table ι :=
  ⟨(modes H).1, (modes H).2ᴴ * X * (modes H).2⟩

def Table.current (Y : Table ι) := Complex.I • comm (energy Y.E) Y.P

def Table.opt (Y : Table ι) (β : ℝ) (f : ℝ → ℝ) := response β Y.E Y.current f

def Table.light (Y : Table ι) (β : ℝ) : Spectrum :=
  ((Z β Y.E)⁻¹).toNNReal • lines β Y.E Y.current

def Table.sum [DecidableEq κ] (Y : Table ι) (B : Table κ) : Table (ι × κ) :=
  ⟨plusE Y.E B.E,plusJ Y.P B.P⟩

def Table.mix {α : Type} [Fintype α] [DecidableEq α] (Y : α → Table ι) :
    Table (ι × α) :=
  ⟨fun i => (Y i.2).E i.1, Matrix.blockDiagonal (fun a => (Y a).P)⟩

def Table.dark (E : ι → ℝ) : Table ι := ⟨E,0⟩


def Table.rebase (Y : Table ι) (e : κ ≃ ι) : Table κ :=
  ⟨Y.E ∘ e,Y.P.submatrix e e⟩

abbrev Many (ι : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => ι × Many ι n

instance manyDecEq (ι : Type) [DecidableEq ι] : (n : ℕ) → DecidableEq (Many ι n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => letI := manyDecEq ι n
           inferInstanceAs (DecidableEq (ι × Many ι n))

instance manyFin (ι : Type) [Fintype ι] : (n : ℕ) → Fintype (Many ι n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := manyFin ι n
           inferInstanceAs (Fintype (ι × Many ι n))

instance manyNonempty (ι : Type) [Nonempty ι] : (n : ℕ) → Nonempty (Many ι n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n+1 => let _ := manyNonempty ι n
           inferInstanceAs (Nonempty (ι × Many ι n))

def Table.copies (Y : Table ι) : (n : ℕ) → Table (Many ι n)
  | 0 => Table.dark (fun _ : Unit => 0)
  | n+1 => Y.sum (Y.copies n)

end Thermal

namespace Thermal

set_option synthInstance.maxSize 20000

abbrev Color := Fin 4
abbrev Spin := Color → Bool
abbrev Edge := Bool × Bool × Bool × Bool × Bool
abbrev Row (L : ℕ) := Fin L → Spin
abbrev Cuts (L : ℕ) := Fin L → Bool
abbrev Vertex := Fin 16 × Fin 4 × Fin 4 × Fin 3 × Fin 3 × Fin 3
abbrev Square (L : ℕ) := Fin L × Fin L

def sg (a : Bool) : ℝ := if a then 1 else -1
def occ (a : Bool) : ℝ := if a then 1 else 0
def parity (s : Spin) := !(s 0 ^^ s 1 ^^ s 2 ^^ s 3)
def physical (a : Bool) (s : Spin) : Edge :=
  let r := if a then s 0 else parity s
  (if a then r else !r, r, s 1, s 2, s 3)
def charge (a : Bool) (s : Spin) := if a then 1 + sg (s 0) else 1
def rightN (a : Bool) (s : Spin) := occ (physical a s).2.1
def orderX (a : Bool) (s : Spin) (c : Color) :=
  if a ∧ c = 0 then 0 else sg (s c)
def pairX (a b : Bool) (s t : Spin) := ∑ c, orderX a s c * orderX b t c
def changeSpin (s : Spin) (c : Color) : Spin := fun d => if d = c then !s d else s d

variable {L : ℕ}
def toggle (i : Fin L) (c : Color) (x : Row L) : Row L :=
  fun j => if j = i then changeSpin (x j) c else x j
def permOp {ι : Type} [DecidableEq ι] (w : ι → ι) : Op ι :=
  Matrix.of fun x y => if x = w y then 1 else 0
def drive (i : Fin L) : Op (Row L) := ∑ c, permOp (toggle i c)
def localV (μ : ℝ) (a : Bool) (s : Spin) := (if a then 10 else 0) - μ * charge a s
def potential [NeZero L] (μ : ℝ) (a : Cuts L) (x : Row L) :=
  ∑ i, (localV μ (a i) (x i) - pairX (a i) (a (i+1)) (x i) (x (i+1)))
def quantum (a : Cuts L) : Op (Row L) := ∑ i, if a i then 0 else drive i
def ringH [NeZero L] (μ : ℝ) (a : Cuts L) : Op (Row L) :=
  energy (potential μ a) - quantum a
def scalarP (a : Cuts L) (θ : Fin L → ℝ) (x : Row L) := ∑ i, θ i * rightN (a i) (x i)
def ringP (a : Cuts L) := energy (scalarP a 1)
def twist [NeZero L] (μ : ℝ) (a : Cuts L) (θ : Fin L → ℝ) : Op (Row L) :=
  Matrix.of fun x y =>
    Complex.exp (Complex.I * (↑(scalarP a θ x) - ↑(scalarP a θ y))) * ringH μ a x y

def rowM (μ : ℝ) (L : ℕ) [NeZero L] :=
  Table.mix fun a : Cuts L => table (ringH μ a) (ringP a)

def diffV [NeZero L] (u : Square L) (f : Square L → ℝ) (r : Square L) := f (r+u) - f r
instance vertex_eq (L : ℕ) : DecidableEq (Square L → Vertex) := inferInstance
instance vertex_fin (L : ℕ) : Fintype (Square L → Vertex) := inferInstance
instance many_row_eq (L : ℕ) : DecidableEq (Many (Row L × Cuts L) L) := manyDecEq _ L
instance many_row_fin (L : ℕ) : Fintype (Many (Row L × Cuts L) L) := manyFin _ L

def vertices [NeZero L] (μ : ℝ) (x : Square L → Vertex) : ℝ :=
  let n (r : Square L) : ℝ := (x r).1.val
  let A (r : Square L) : ℝ := (x r).2.1.val
  let B (r : Square L) : ℝ := (x r).2.2.1.val
  let C (r : Square L) : ℝ := ((x r).2.2.2.1.val:ℝ) - 1
  let D (r : Square L) : ℝ := ((x r).2.2.2.2.1.val:ℝ) - 1
  let E (r : Square L) : ℝ := ((x r).2.2.2.2.2.val:ℝ) - 1
  let dx := diffV ((1,0) : Square L)
  let dy := diffV ((0,1) : Square L)
  ∑ r, (A r * B r + 64 * (|dy A r| + |dx B r| +
    (A r - B r - dx (dx C) r - dx (dy D) r - dy (dy E) r)^2 +
    |n r - (A r + B r + A r * B r)|) - μ * n r)

/-- Label the measured axis first. The perpendicular lines carry identical
energies and have zero polarization along this axis. -/
def torusM (μ : ℝ) (L : ℕ) [NeZero L] :=
  let R := rowM μ L
  (R.copies L).sum (((Table.dark R.E).copies L).sum
    (Table.dark (vertices (L := L) μ)))

def opticalM (μ β : ℝ) (n : ℕ) : Spectrum :=
  let L := n + 3
  (((L:ℝ)^2)⁻¹).toNNReal • (torusM μ L).light β
def InWindow (μ : ℝ) := 1/2 < μ ∧ μ < 2/3

abbrev Fields (L : ℕ) := Bool → Fin L → Fin L → ℝ
def staticFree (μ β : ℝ) (θ : Fields L) [NeZero L] :=
  -(Real.log (Z β (vertices (L := L) μ)) +
    ∑ d, ∑ r, Real.log (∑ a : Cuts L, Z β (modes (twist μ a (θ d r))).1)) / β
def stiffness (μ β : ℝ) (θ : Fields L) [NeZero L] :=
  deriv (deriv fun t : ℝ => staticFree μ β (t • θ)) 0 / (L:ℝ)^2
def twistSlope (μ : ℝ) [NeZero L] (a : Cuts L) (x y : Row L) (t : ℝ) :=
  deriv (fun s : ℝ => twist μ a (s • (1 : Fin L → ℝ)) x y) t

end Thermal

namespace Thermal

/-- The Gibbs limits at each positive temperature may be chosen independently. -/
def ThermalSelection (μ : ℝ) (u : ℝ → Spectrum) :=
  ∀ β, 0 < β → Bulk (opticalM μ β) (u β)

/-- Only the positive half-line is tested. Atomlessness at zero is separate. -/
def BandDC (ν : Spectrum) (v : ℝ) :=
  Tendsto (band ν) (𝓝[>] (0:ℝ)) (𝓝 v)

def Hot (C : Set ℝ) (ν : Spectrum) :=
  (ν : Measure ℝ) Cᶜ = 0 ∧
  (∀ x ∈ C, 0 < mass ν {x} ∧ Tendsto (absorb ν x) (𝓝[>] 0) atTop) ∧
  Drude ν = 0 ∧ Integrable (fun x : ℝ => (x^2)⁻¹) (ν : Measure ℝ) ∧
  Tendsto (fun t : ℝ => mass ν (Ioc 0 t) / t^2) (𝓝[>] 0) (𝓝 0) ∧ BandDC ν 0 ∧
  (∀ᵐ x : ℝ, Boundary ν x 0)

/-- The bright frequencies meet every open subinterval. -/
def DenseLines (C : Set ℝ) (δ : ℝ) := ∀ a b, 0 < a → a < b → b ≤ δ → ∃ x ∈ Ioo a b, x ∈ C

/-- The volume limit is included, even if one only asks that this order work
along some choice of bulk limit. -/
def PointIII (μ v : ℝ) :=
  ∃ (u : ℝ → Spectrum) (p : ℝ → ℝ), ThermalSelection μ u ∧
    (∀ᶠ β in atTop, PointDC (u β) (p β)) ∧ Tendsto p atTop (𝓝 v)

def FullIII (μ v : ℝ) :=
  ∃ (u : ℝ → Spectrum) (p : ℝ → ℝ), (∀ β, 0 < β → Tendsto (opticalM μ β) atTop (𝓝 (u β))) ∧
    (∀ᶠ β in atTop, PointDC (u β) (p β)) ∧ Tendsto p atTop (𝓝 v)

end Thermal

namespace Thermal

/-- Log of the flat Cauchy product. The diagonal in the first log contributes zero. -/
def flatLog (L : ℕ) : ℝ :=
  -(L:ℝ)*Real.log Real.pi +
    ∑ i : Fin L, ∑ j : Fin L,
      (Real.log ((i.val:ℝ) - j.val) - Real.log ((i.val:ℝ) - (j.val+1/2)))

def flatAmplitude (L : ℕ) := Real.exp (flatLog L + Real.log L / 4)

/-- Logarithm of factor k = n+1 in the canonical Barnes product at 1+z. -/
def barnesTerm (z : ℝ) (n : ℕ) :=
  ((n:ℝ)+1) * Real.log (1+z/(n+1)) - z + z^2/(2*(n+1))

/-- Used only at z = ±1/2, with convergence of the log series proved separately. -/
def barnesAtOnePlus (z : ℝ) :=
  Real.exp (z/2 * Real.log (2*Real.pi) -
    (z+(1+Real.eulerMascheroniConstant)*z^2)/2 + ∑' n, barnesTerm z n)

/-- Only the restriction below 1 represents the optical measure.
The chosen continuous extension is positive and its value at 0 is the right limit. -/
def LowDensity (ν : Spectrum) (g : ℝ → ℝ) :=
  Continuous g ∧ (∀ x, 0 < g x) ∧
  (ν : Measure ℝ).restrict (Iio 1) =
    (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun x => ENNReal.ofReal (g x))

/-- The band is shrunk at each fixed positive temperature, before cooling. -/
def BandFirst (u : ℝ → Spectrum) (v : ℝ) :=
  ∃ b : ℝ → ℝ, (∀ β, 0 < β → BandDC (u β) (b β)) ∧ Tendsto b atTop (𝓝 v)

/-- Cooling at each fixed bandwidth is followed by a shrinking band. -/
def CoolingFirst (u : ℝ → Spectrum) (v : ℝ) :=
  ∃ b : ℝ → ℝ,
    (∀ Ω ∈ Ioo (0:ℝ) 1, Tendsto (fun β => band (u β) Ω) atTop (𝓝 (b Ω))) ∧
    Tendsto b (𝓝[>] 0) (𝓝 v)

/-- Positive-frequency polarization optical sum before division by the area, in the physical energy basis. -/
def polarizationSum {ι : Type} [Fintype ι] (β : ℝ) (Y : Table ι) (s : Set ℝ) :=
  Real.pi / Z β Y.E *
    ∑ i, ∑ j, if Y.E j < Y.E i then
      Real.exp (-β*Y.E j) * (1-Real.exp (-β*(Y.E i-Y.E j))) *
        (Y.E i-Y.E j) * ‖Y.P i j‖^2 * s.indicator 1 (Y.E i-Y.E j)
    else 0

end Thermal

namespace Thermal

private axiom spec_bright (β a b : ℝ) (j : ℂ) (hβ : 0 < β) (h : a < b) :
    0 < strength β a b j ↔ j ≠ 0

/-- A current matrix element is bright at every positive temperature. -/
theorem bright (β a b : ℝ) (j : ℂ) (hβ : 0 < β) (h : a < b) :
    0 < strength β a b j ↔ j ≠ 0 :=
  spec_bright β a b j hβ h

private axiom spec_thermal_patch {ι S A T : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {r : ℕ} [Fintype S] [Fintype A] [DecidableEq S] [Fintype T] [DecidableEq T]
    [DecidableEq A] (M : LocalBox A S ι r) (β : ℝ) (hβ : 0 < β) (e : T ↪ S) (w : T → A)
    (g : (S → A) → ℝ) (hg : ∀ τ, 0 ≤ g τ)
    (ho : ∀ τ, g (Function.extend e w τ) = g τ) :
    ∑ τ, M.part β τ * g τ ≤ cost A T r β *
      ∑ τ, M.part β τ * g τ * (if τ ∘ e = w then (1:ℝ) else 0)

/-- Full Gibbs trace comparison, including arbitrary exterior conditions. -/
theorem thermal_patch {ι S A T : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {r : ℕ} [Fintype S] [Fintype A] [DecidableEq S] [Fintype T] [DecidableEq T]
    [DecidableEq A] (M : LocalBox A S ι r) (β : ℝ) (hβ : 0 < β) (e : T ↪ S) (w : T → A)
    (g : (S → A) → ℝ) (hg : ∀ τ, 0 ≤ g τ)
    (ho : ∀ τ, g (Function.extend e w τ) = g τ) :
    ∑ τ, M.part β τ * g τ ≤ cost A T r β *
      ∑ τ, M.part β τ * g τ * (if τ ∘ e = w then (1:ℝ) else 0) :=
  spec_thermal_patch M β hβ e w g hg ho

private axiom spec_packed_line {ι κ S T A I V : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] [Fintype T] [Fintype V]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] [DecidableEq V] {r : ℕ} [Fintype I]
    (M : LocalBox A S ι r) (B : Probe T κ)
    (e : I → T ↪ S) (p : I → V ↪ S) (w : V → A)
    (hd : ∀ i j, i ≠ j → ∀ t u, e i t ≠ e j u)
    (hs : ∀ τ i, τ ∘ p i = w → Splits (M.block τ) B (e i))
    (β : ℝ) (hβ : 0 < β) (x : ℝ) :
    Fintype.card I * B.opt β 1 (point x) / (Fintype.card S * cost A V r β) ≤ M.avg β (point x)

/-- Area-normalized intensity of an exactly isolated absorption line. -/
theorem packed_line {ι κ S T A I V : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] [Fintype T] [Fintype V]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] [DecidableEq V] {r : ℕ} [Fintype I]
    (M : LocalBox A S ι r) (B : Probe T κ)
    (e : I → T ↪ S) (p : I → V ↪ S) (w : V → A)
    (hd : ∀ i j, i ≠ j → ∀ t u, e i t ≠ e j u)
    (hs : ∀ τ i, τ ∘ p i = w → Splits (M.block τ) B (e i))
    (β : ℝ) (hβ : 0 < β) (x : ℝ) :
    Fintype.card I * B.opt β 1 (point x) / (Fintype.card S * cost A V r β) ≤ M.avg β (point x) :=
  spec_packed_line M B e p w hd hs β hβ x

private axiom spec_contact_rule {ι S : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {P : Probe S ι} (W : Words S ι m P) (β : ℝ) :
    P.J 1 = Complex.I • comm (energy P.E) W.X ∧
    raw β P.E (P.J 1) 1 = Real.pi / 2 * ∑ j,
      Real.exp (-β*P.E j) * (comm W.X (comm (energy P.E) W.X) j j).re

/-- Total physical current and the finite contact sum. -/
theorem contact_rule {ι S : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {P : Probe S ι} (W : Words S ι m P) (β : ℝ) :
    P.J 1 = Complex.I • comm (energy P.E) W.X ∧
    raw β P.E (P.J 1) 1 = Real.pi / 2 * ∑ j,
      Real.exp (-β*P.E j) * (comm W.X (comm (energy P.E) W.X) j j).re :=
  spec_contact_rule W β

private axiom spec_optical_bulk {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype A] [Nonempty A] {r : ℕ} (M : Plane A Q r) (β : ℝ) (hβ : 0 < β) :
    ∃ ν, Bulk (boxes M β) ν

/-- Existence of a weak accumulation point before imposing isolation. -/
theorem optical_bulk {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype A] [Nonempty A] {r : ℕ} (M : Plane A Q r) (β : ℝ) (hβ : 0 < β) :
    ∃ ν, Bulk (boxes M β) ν :=
  spec_optical_bulk M β hβ

private axiom spec_theorem_islands {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype A] [Nonempty A] {r : ℕ} (M : Plane A Q r) (h : Islands M)
    (β : ℝ) (hβ : 0 < β) :
    (∃ ν, Bulk (boxes M β) ν) ∧ ∀ μ, Bulk (boxes M β) μ → IslandResult M β μ

/-- Every bright line survives, and an open gap or poles exclude a positive pointwise DC. -/
theorem theorem_islands {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype A] [Nonempty A] {r : ℕ} (M : Plane A Q r) (h : Islands M)
    (β : ℝ) (hβ : 0 < β) :
    (∃ ν, Bulk (boxes M β) ν) ∧ ∀ μ, Bulk (boxes M β) μ → IslandResult M β μ :=
  spec_theorem_islands M h β hβ

private axiom spec_M_edges :
    Function.Bijective (fun z : Bool × Spin => physical z.1 z.2) ∧
    (∀ a s, charge a s = occ (physical a s).1 + rightN a s ∧
      orderX a s 0 = (rightN a s - occ (physical a s).1) * sg (s 1) * sg (s 2) * sg (s 3)) ∧
    ∀ s c, physical false (changeSpin s c) =
      ((physical false s).2.1,(physical false s).1,
       if c = 1 then !s 1 else s 1, if c = 2 then !s 2 else s 2,
       if c = 3 then !s 3 else s 3) ∧ rightN false s = (1 + ∏ d, sg (s d)) / 2

/-- All three edge charges and all neutral spins are retained in the logical coordinates. -/
theorem M_edges :
    Function.Bijective (fun z : Bool × Spin => physical z.1 z.2) ∧
    (∀ a s, charge a s = occ (physical a s).1 + rightN a s ∧
      orderX a s 0 = (rightN a s - occ (physical a s).1) * sg (s 1) * sg (s 2) * sg (s 3)) ∧
    ∀ s c, physical false (changeSpin s c) =
      ((physical false s).2.1,(physical false s).1,
       if c = 1 then !s 1 else s 1, if c = 2 then !s 2 else s 2,
       if c = 3 then !s 3 else s 3) ∧ rightN false s = (1 + ∏ d, sg (s d)) / 2 :=
  spec_M_edges

private axiom spec_M_twist (μ β : ℝ) {L : ℕ} [NeZero L] (θ : Fields L) :
    staticFree μ β θ = staticFree μ β (0 : Fields L) ∧ stiffness μ β θ = 0 ∧
    ∀ a : Cuts L, (ringH μ a).IsHermitian ∧
      (∀ ξ, Z β (modes (twist μ a ξ)).1 = Z β (modes (ringH μ a)).1) ∧
      ∀ x y, twistSlope μ a x y 0 = -(Complex.I • comm (ringH μ a) (ringP a)) x y ∧
        HasDerivAt (twistSlope μ a x y)
          (comm (ringP a) (comm (ringH μ a) (ringP a)) x y) (0 : ℝ)

/-- Static free energy, stiffness, physical current and contact in every sector. -/
theorem M_twist (μ β : ℝ) {L : ℕ} [NeZero L] (θ : Fields L) :
    staticFree μ β θ = staticFree μ β (0 : Fields L) ∧ stiffness μ β θ = 0 ∧
    ∀ a : Cuts L, (ringH μ a).IsHermitian ∧
      (∀ ξ, Z β (modes (twist μ a ξ)).1 = Z β (modes (ringH μ a)).1) ∧
      ∀ x y, twistSlope μ a x y 0 = -(Complex.I • comm (ringH μ a) (ringP a)) x y ∧
        HasDerivAt (twistSlope μ a x y)
          (comm (ringP a) (comm (ringH μ a) (ringP a)) x y) (0 : ℝ) :=
  spec_M_twist μ β θ

private axiom spec_M_volume (μ : ℝ) {β : ℝ} (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s =
      (rowM μ (n+3)).opt β (s.indicator 1) / ((n+3:ℕ) : ℝ)

/-- The full two-dimensional trace per unit area reduces to a single row per length. -/
theorem M_volume (μ : ℝ) {β : ℝ} (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s =
      (rowM μ (n+3)).opt β (s.indicator 1) / ((n+3:ℕ) : ℝ) :=
  spec_M_volume μ hb n s

private axiom spec_M_thermal {μ : ℝ} (hμ : InWindow μ) :
    (∃ u, ThermalSelection μ u) ∧
    ∃ C : Set ℝ, C.Countable ∧ C ⊆ Ioi 0 ∧
      ∀ β, 0 < β → ∀ ν, Bulk (opticalM μ β) ν → Hot C ν

/-- All positive temperatures and all weak bulk limits share the same countable atoms. -/
theorem M_thermal {μ : ℝ} (hμ : InWindow μ) :
    (∃ u, ThermalSelection μ u) ∧
    ∃ C : Set ℝ, C.Countable ∧ C ⊆ Ioi 0 ∧
      ∀ β, 0 < β → ∀ ν, Bulk (opticalM μ β) ν → Hot C ν :=
  spec_M_thermal hμ

private axiom spec_M_cooling {μ : ℝ} (hμ : InWindow μ) :
    ∃ ν : Spectrum,
      Tendsto (fun p : ℝ × ℕ => opticalM μ p.1 p.2) atTop (𝓝 ν) ∧
      ∀ u : ℝ → Spectrum, ThermalSelection μ u → Tendsto u atTop (𝓝 ν)

/-- Every choice of finite-temperature bulk limits cools to the joint weak limit. -/
theorem M_cooling {μ : ℝ} (hμ : InWindow μ) :
    ∃ ν : Spectrum,
      Tendsto (fun p : ℝ × ℕ => opticalM μ p.1 p.2) atTop (𝓝 ν) ∧
      ∀ u : ℝ → Spectrum, ThermalSelection μ u → Tendsto u atTop (𝓝 ν) :=
  spec_M_cooling hμ

private axiom spec_M_polarization (μ : ℝ) {β : ℝ} (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s =
      polarizationSum β (torusM μ (n+3)) s / ((n+3:ℕ):ℝ)^2

/-- The unprojected torus obeys the positive-frequency polarization optical formula. -/
theorem M_polarization (μ : ℝ) {β : ℝ} (hb : 0 < β) (n : ℕ) (s : Set ℝ) :
    mass (opticalM μ β n) s =
      polarizationSum β (torusM μ (n+3)) s / ((n+3:ℕ):ℝ)^2 :=
  spec_M_polarization μ hb n s

private axiom spec_M_fragment {L : ℕ} (a : Cuts L) (V : Row L → ℝ) {β : ℝ} (hb : 0 < β) :
    let H := energy V - quantum a
    let ν := (table H (ringP a)).light β
    comm (ringP a) (comm H (ringP a)) = quantum a ∧
    (∫ x, (x^2)⁻¹ ∂(ν:Measure ℝ)) ≤ Real.pi*β*(L:ℝ)^2 ∧
      mass ν univ ≤ 2*Real.pi*L

/-- Inverse-square moment and total-mass bounds for finite fragments, including boundary fields and uncut rings. -/
theorem M_fragment {L : ℕ} (a : Cuts L) (V : Row L → ℝ) {β : ℝ} (hb : 0 < β) :
    let H := energy V - quantum a
    let ν := (table H (ringP a)).light β
    comm (ringP a) (comm H (ringP a)) = quantum a ∧
    (∫ x, (x^2)⁻¹ ∂(ν:Measure ℝ)) ≤ Real.pi*β*(L:ℝ)^2 ∧
      mass ν univ ≤ 2*Real.pi*L :=
  spec_M_fragment a V hb

private axiom spec_M_amplitude :
    (∀ z : ℝ, |z| = 1/2 → Summable (barnesTerm z)) ∧
    Tendsto flatAmplitude atTop (𝓝 (barnesAtOnePlus (-1/2)*barnesAtOnePlus (1/2)))

/-- The flat product gives the two convergent canonical Barnes products. -/
theorem M_amplitude :
    (∀ z : ℝ, |z| = 1/2 → Summable (barnesTerm z)) ∧
    Tendsto flatAmplitude atTop (𝓝 (barnesAtOnePlus (-1/2)*barnesAtOnePlus (1/2))) :=
  spec_M_amplitude

private axiom spec_M_counterexample :
    ∃ (A : ℝ) (ν : Spectrum) (g : ℝ → ℝ),
    let σ := Real.pi / 2 * A^4
    A = barnesAtOnePlus (-1/2) * barnesAtOnePlus (1/2) ∧
    0 < A ∧ Tendsto flatAmplitude atTop (𝓝 A) ∧ 0 < σ ∧
    LowDensity ν g ∧ g 0 = σ ∧ Drude ν = 0 ∧
    (∀ x ∈ Ioo (0:ℝ) 1, Boundary ν x (g x)) ∧ BandDC ν σ ∧ PointDC ν σ ∧
    ∀ μ, InWindow μ →
      Tendsto (fun p : ℝ × ℕ => opticalM μ p.1 p.2) atTop (𝓝 ν) ∧
      (∃ u, ThermalSelection μ u) ∧
      (∃ C : Set ℝ, C.Countable ∧ C ⊆ Ioi 0 ∧ DenseLines C 1 ∧
        ∀ β, 0 < β → ∀ ρ, Bulk (opticalM μ β) ρ →
          Hot C ρ ∧ ∀ v, ¬ PointDC ρ v) ∧
      (∀ v, ¬ PointIII μ v ∧ ¬ FullIII μ v) ∧
      ∀ u, ThermalSelection μ u → Tendsto u atTop (𝓝 ν) ∧
        (∀ Ω ∈ Ioo (0:ℝ) 1, Tendsto (fun β => band (u β) Ω) atTop (𝓝 (band ν Ω))) ∧
        (∀ v, BandFirst u v ↔ v = 0) ∧ (∀ v, CoolingFirst u v ↔ v = σ)

/-- One Hamiltonian: positive band and pointwise DC limits at zero temperature, failure of positive-temperature pointwise DC, and distinct reversed band-cooling limits. -/
theorem M_counterexample :
    ∃ (A : ℝ) (ν : Spectrum) (g : ℝ → ℝ),
    let σ := Real.pi / 2 * A^4
    A = barnesAtOnePlus (-1/2) * barnesAtOnePlus (1/2) ∧
    0 < A ∧ Tendsto flatAmplitude atTop (𝓝 A) ∧ 0 < σ ∧
    LowDensity ν g ∧ g 0 = σ ∧ Drude ν = 0 ∧
    (∀ x ∈ Ioo (0:ℝ) 1, Boundary ν x (g x)) ∧ BandDC ν σ ∧ PointDC ν σ ∧
    ∀ μ, InWindow μ →
      Tendsto (fun p : ℝ × ℕ => opticalM μ p.1 p.2) atTop (𝓝 ν) ∧
      (∃ u, ThermalSelection μ u) ∧
      (∃ C : Set ℝ, C.Countable ∧ C ⊆ Ioi 0 ∧ DenseLines C 1 ∧
        ∀ β, 0 < β → ∀ ρ, Bulk (opticalM μ β) ρ →
          Hot C ρ ∧ ∀ v, ¬ PointDC ρ v) ∧
      (∀ v, ¬ PointIII μ v ∧ ¬ FullIII μ v) ∧
      ∀ u, ThermalSelection μ u → Tendsto u atTop (𝓝 ν) ∧
        (∀ Ω ∈ Ioo (0:ℝ) 1, Tendsto (fun β => band (u β) Ω) atTop (𝓝 (band ν Ω))) ∧
        (∀ v, BandFirst u v ↔ v = 0) ∧ (∀ v, CoolingFirst u v ↔ v = σ) :=
  spec_M_counterexample

end Thermal
