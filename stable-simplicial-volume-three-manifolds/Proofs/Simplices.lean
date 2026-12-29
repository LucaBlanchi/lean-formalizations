module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Simplicial
open CategoryTheory Finset

namespace JSJLocal

noncomputable section

universe u v w
variable {X : SSet.{u}} {m n d q : ℕ} {R : Type v} [CommRing R]

/-- The order map selecting vertices starting at offset `k`. All uses as faces
satisfy `k + d ≤ n`; truncation just makes the function total. -/
def segment (d n k : ℕ) : ⦋d⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom {
    toFun := fun j => ⟨min (k + j.val) n, by omega⟩
    monotone' := by
      intro i j h
      change i.val ≤ j.val at h
      exact show min (k + i.val) n ≤ min (k + j.val) n by omega
  }

/-- Skip vertex `i` of an `(n + 1)`-simplex (the last vertex for `i > n`). -/
def skip (n i : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom {
    toFun := fun j => ⟨if j.val < i then j.val else j.val + 1, by split <;> omega⟩
    monotone' := by
      intro a b h
      change a.val ≤ b.val at h
      change (if a.val < i then a.val else a.val + 1) ≤ (if b.val < i then b.val else b.val + 1)
      split_ifs <;> omega
  }

def front (d : ℕ) (x : X _⦋n⦌) : X _⦋d⦌ := X.map (segment d n 0).op x

def back (q : ℕ) (x : X _⦋n⦌) : X _⦋q⦌ := X.map (segment q n (n-q)).op x

def face (i : ℕ) (x : X _⦋n+1⦌) : X _⦋n⦌ := X.map (skip n i).op x

/-- An unnormalized cocycle with values in an arbitrary module. -/
def Closed (R : Type v) [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]
    (a : X _⦋d⦌ → V) : Prop :=
  ∀ x : X _⦋d+1⦌, ∑ i ∈ range (d+2), (-1:R)^i • a (face i x) = 0

def δ (R : Type v) [CommRing R] {V : Type w} [AddCommGroup V] [Module R V] (a : X _⦋d⦌ → V)
    (x : X _⦋d+1⦌) : V := ∑ i ∈ range (d+2), (-1:R)^i • a (face i x)

/-- A list of simplices with coefficients is a cycle if the integral
against every coboundary vanishes. -/
def Cycle {I : Type*} (s : Finset I) (c : I → R) (x : I → X _⦋m+1⦌) : Prop :=
  ∀ a : X _⦋m⦌ → R, ∑ i ∈ s, c i * δ R a (x i) = 0

def width : ℕ → ℕ
  | 0 => 2
  | k+1 => width k + 2

/-- The pairing cochain u^k cup y cup z. -/
def form (a y : X _⦋2⦌ → R) (z : X _⦋1⦌ → R) :
    (k : ℕ) → X _⦋width k+1⦌ → R
  | 0, x => y (front 2 x) * z (back 1 x)
  | k+1, x => a (front 2 x) * form a y z k (back (width k+1) x)

end
end JSJLocal
