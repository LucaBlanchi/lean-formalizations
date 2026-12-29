module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fintype

/-! Product success scores at a fixed query rate. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

abbrev Word (X : Type) (n : ℕ) := Fin n → X
abbrev Games (X : Type) := ∀ n : ℕ, Set (Word X n → ℝ)
abbrev Bounds := ℕ → Set ℝ

variable {X : Type} [Fintype X] {m n : ℕ}

def join (f : Word X m → ℝ) (g : Word X n → ℝ) (x : Word X (m+n)) :=
  f (x ∘ Fin.castAdd n) * g (x ∘ Fin.natAdd m)

def mix {I : Type} [Fintype I] (f : I → Word X n → ℝ) (x : Word X n) :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, f i x

structure Closed (G : Games X) : Prop where
  bounded : ∀ {n} {f}, f ∈ G n → ∀ x, 0 ≤ f x ∧ f x ≤ 1
  base : ∃ ρ : ℝ, 0 < ρ ∧ ∀ n, ∃ f ∈ G n, ∀ x, ρ^n ≤ f x
  product : ∀ {m n f g}, f ∈ G m → g ∈ G n → join f g ∈ G (m+n)
  shuffle : ∀ {n f}, f ∈ G n → ∀ e : Equiv.Perm (Fin n), (fun x => f (x ∘ e)) ∈ G n
  uniform : ∀ {n} (I : Type) [Fintype I] [Nonempty I] (f : I → Word X n → ℝ),
    (∀ i, f i ∈ G n) → mix f ∈ G n

def law (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ (∑ x,p x) = 1

def payoff (p : X → ℝ) (f : Word X n → ℝ) := ∑ x : Word X n, (∏ i,p (x i))*f x

def prior (G : Games X) (p : X → ℝ) : Bounds :=
  fun n => {a | ∃ f ∈ G n, a ≤ payoff p f}

def worst (G : Games X) : Bounds := fun n => {a | ∃ f ∈ G n, ∀ x,a ≤ f x}

def rate (B : Bounds) : ℝ := sSup {a : ℝ | 0 ≤ a ∧ ∃ n : ℕ, 0 < n ∧ a^n ∈ B n}

def root (B : Bounds) (n : ℕ) := (sSup (B n)) ^ ((n:ℝ)⁻¹)

end DirectProduct
