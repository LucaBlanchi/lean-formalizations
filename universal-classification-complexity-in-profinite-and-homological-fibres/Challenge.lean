module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Rat.Floor
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FiniteIndexNormalSubgroup
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid CategoryTheory ProfiniteGrp ProfiniteCompletion

abbrev Double (R : Type) [Group R] := Coprod R R

def Invisible (Q : Type) [Group Q] :=
  ∀ (D : Type) [Group D] [Finite D] (φ : Q →* D) (q : Q), φ q = 1

abbrev Lattice (ι : Type) := Multiplicative (ι → ℤ)

abbrev Plane := Lattice (Fin 2)
abbrev RankFour := Plane × Plane

def NoTorsion (G : Type) [Group G] := ∀ (x : G) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1

def AbstractComm (G H : Type) [Group G] [Group H] :=
  ∃ (K : Subgroup G) (L : Subgroup H), K.FiniteIndex ∧ L.FiniteIndex ∧ Nonempty (K ≃* L)

abbrev Hat (G : Type) [Group G] := completion (GrpCat.of G)

def area (x y : Plane) := x.toAdd 0 * y.toAdd 1 - x.toAdd 1 * y.toAdd 0

def Special {G : Type} [Group G] (σ : G →* MulAut Plane) :=
  ∀ w x y, area (σ w x) (σ w y) = area x y

variable {V R : Type} [CommGroup V] [Group R]

def Rigid (σ : R →* MulAut V) :=
  ∀ (W : Type) [Group W] (p q : W →* R), p.range.FiniteIndex → q.range.FiniteIndex →
    ∀ T : V →* V, T ≠ 1 → (∀ w a, T (σ (p w) a) = σ (q w) (T a)) →
      ∃ c : R, ∀ w, q w = MulAut.conj c (p w)

abbrev Base (Y : Type) := Double (FreeGroup Y)

def FiniteRecipe {X Y : Type} (ρ : FreeGroup X → Base Y →* MulAut RankFour) :=
  ∃ (A B : Base Y →* MulAut Plane) (E : FreeGroup X →* MulAut Plane)
    (t : MulAut Plane), Special A ∧ Special B ∧ Special E ∧
    (∀ a b, area (t a) (t b) = area a b) ∧
    ∀ w b, ρ w (Coprod.inl b) = MulEquiv.prodCongr (A (Coprod.inl b)) (B (Coprod.inl b)) ∧
      ρ w (Coprod.inr b) = MulEquiv.prodCongr (A (Coprod.inr b))
        (MulAut.conj (E w * t) (B (Coprod.inr b)))

abbrev GroupOf {Y : Type} (φ : Base Y →* MulAut RankFour) :=
  SemidirectProduct RankFour (Base Y) φ

def Classifies {K X Y : Type} [Group K] (π : FreeGroup X →* K)
    (ρ : FreeGroup X → Base Y →* MulAut RankFour) :=
  (∀ w, Group.IsFinitelyPresented (GroupOf (ρ w)) ∧ Group.ResiduallyFinite (GroupOf (ρ w)) ∧
    NoTorsion (GroupOf (ρ w))) ∧
  ∀ s t, Nonempty (Hat (GroupOf (ρ s)) ≅ Hat (GroupOf (ρ t))) ∧
    (Nonempty (GroupOf (ρ s) ≃* GroupOf (ρ t)) ↔ π s = π t) ∧
    (AbstractComm (GroupOf (ρ s)) (GroupOf (ρ t)) ↔ π s = π t)

namespace Line

def vec {K : Type} (x y : K) : Fin 2 → K := fun i => if i = 0 then x else y

end Line

abbrev Signed := ℕ × ℕ
abbrev Coordinates := Signed × Signed

def val (x : Signed) : ℤ := x.1 - (x.2 : ℤ)
def read (p : Coordinates) : Plane := .ofAdd (Line.vec (val p.1) (val p.2))
def read4 (p : Coordinates × Coordinates) : RankFour := (read p.1, read p.2)

abbrev Code := Coordinates × Coordinates

/-- Section 2. A finitely presented overgroup without finite quotients and with a marker. -/
theorem invisible_overgroup (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : Infinite K)
      (i : G →* K) (z : K), Function.Injective i ∧ z⁻¹ ≠ z ∧ Invisible K := by
  sorry

/-- Section 3. Rigidity of integral intertwiners on finite-index subgroups. -/
theorem rigid_action (Y : Type) [Finite Y] (hy : 3 ≤ Nat.card Y) :
    ∃ σ : FreeGroup Y →* MulAut Plane, Special σ ∧ Rigid σ := by
  sorry

/-- Theorem A. Primitive recursive encoding of the word problem of any finite presentation. -/
theorem encode_words {n : ℕ} (S : Set (FreeGroup (Fin n))) [Finite S] :
    ∃ (Y : Type) (_ : Finite Y) (m : ℕ) (_ : Base Y ≃* FreeGroup (Fin m))
      (ρ : FreeGroup (Fin n) → Base Y →* MulAut RankFour),
      FiniteRecipe ρ ∧ Classifies (PresentedGroup.mk S) ρ ∧
      ∀ b : Base Y, ∀ p : RankFour, ∃ f : List (Fin n × Bool) → Code,
        Primrec f ∧ ∀ w, read4 (f w) = ρ (FreeGroup.mk w) b p := by
  sorry

end ProfiniteFibres
