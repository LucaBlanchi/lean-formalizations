module

public import Proofs.Dimension

@[expose] public section

open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

/-- A simplicial action preserving A, with a representation by units.
In the intended application X is the lifted space and ρ is the canonical
map of deck transformations into a crossed product. -/
structure Deck (A : X.Subcomplex) (Γ : Type u) [Group Γ] (D : Type u) [Ring D] where
  act : ∀ {d}, Γ → X _⦋d⦌ → X _⦋d⦌
  one : ∀ {d} (x : X _⦋d⦌), act 1 x = x
  mul : ∀ {d} (g h : Γ) (x : X _⦋d⦌), act (g*h) x = act g (act h x)
  natural : ∀ {m n} (g : Γ) (x : X _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n⦌),
    X.map f.op (act g x) = act g (X.map f.op x)
  preserves : ∀ {d} (g : Γ) (x : X _⦋d⦌), x ∈ A.obj _ → act g x ∈ A.obj _
  ρ : Γ →* Dˣ

namespace Deck
variable (G : Deck A Γ D)

abbrev Ch (D : Type u) [Ring D] (X : SSet.{u}) (d : ℕ) := X _⦋d⦌ →₀ D

/-- Boundary with coefficients in the lifted complex. -/
def edge (x : X _⦋n+1⦌) (r : D) : Ch D X n :=
  ∑ i ∈ range (n+2), (-1:ℤ)^i • Finsupp.single (face i x) r

/-- Conjugate balance on the source, over the integers. -/
def source (n : ℕ) : Submodule ℤ (Ch D X n) :=
  Submodule.span ℤ {c | ∃ x ∈ A.obj _, ∃ r, c = Finsupp.single x r} ⊔
    Submodule.span ℤ {c | ∃ g : Γ, ∃ x r, c = Finsupp.single (G.act g x) r -
      Finsupp.single x ((G.ρ g⁻¹ : Dˣ).val * r * (G.ρ g).val)}

def homologous (c b : Ch D X m) : Prop :=
  c-b ∈ G.source m ⊔ Submodule.span ℤ {z | ∃ x r, z = edge (n := m) x r}

def isCycle : {m : ℕ} → Ch D X m → Prop := fun {m} c => match m, c with
  | Nat.zero, _ => True
  | n+1, c => ∑ j : c.support, edge j.val (c j) ∈ G.source n

/-- Target tensor relations use ordinary right multiplication, so
the quotient of chains by relative boundaries is a left D-module. -/
def targetRel (n : ℕ) : Submodule D (Ch D X n) :=
  (Submodule.span D {c | ∃ x ∈ A.obj _, ∃ r, c = Finsupp.single x r} ⊔
    Submodule.span D {c | ∃ g : Γ, ∃ x r, c = Finsupp.single (G.act g x) r -
      Finsupp.single x (r * (G.ρ g).val)}) ⊔
      Submodule.span D {z | ∃ x r, z = edge (n := n) x r}

abbrev Output (q : ℕ) := Ch D X q ⧸ G.targetRel q

def cls (x : X _⦋q⦌) : D →ₗ[D] G.Output q :=
  (G.targetRel q).mkQ.comp (Finsupp.lsingle x)

def coc (d : ℕ) : Submodule D (X _⦋d⦌ → D) where
  carrier := {a | Closed ℤ a ∧ ∀ g x, a (G.act g x) = a x * (G.ρ g⁻¹).val}
  zero_mem' := by constructor; · intro x; simp
                  · intro g x; simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor
    · intro x
      simp only [Pi.add_apply, smul_add, sum_add_distrib, ha x, hb x, zero_add]
    · intro g x
      simp only [Pi.add_apply, ha', hb', add_mul]
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    constructor
    · intro x
      simp only [Pi.smul_apply, smul_comm _ r, ← smul_sum, ha x, smul_zero]
    · intro g x
      simp only [Pi.smul_apply, ha', smul_eq_mul, mul_assoc]

def eval (c : Ch D X m) (d : ℕ) : G.coc d →ₗ[D] (↥c.support → D) where
  toFun := fun a j => a.val (front d j.val) * c j
  map_add' := by intros; funext; simp [add_mul]
  map_smul' := by intros; funext; simp [mul_assoc]

def read (c : Ch D X m) (q : ℕ) : (↥c.support → D) →ₗ[D] G.Output q where
  toFun := fun w => ∑ j : c.support, G.cls (back q j.val) (w j)
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sum]

def cap (c : Ch D X m) (d : ℕ) : G.coc d →ₗ[D] G.Output (m-d) :=
  (G.read c (m-d)).comp (G.eval c d)

def parity (L : Dimension D) (b : Ch D X m) (ε : ℕ) :=
  ∑ d ∈ degrees m ε, L.size (G.cap b d).range

end Deck

end
end CapVolume
