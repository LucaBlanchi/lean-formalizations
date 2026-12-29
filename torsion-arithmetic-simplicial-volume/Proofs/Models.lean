module

public import Proofs.FiniteFaces
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
open Matrix
namespace BoundaryMinors

variable {F X : Type*} {I : Type} [Fintype I] {A : Type*} [Ring A]

def Cycle (B : Matrix X F ℤ) (s : I → X) (x : I → A) :=
  ∀ f, ∑ i, x i * (B (s i) f : A) = 0

def Fundamental (B : Matrix X F ℤ) (w : X → ℤ) (s : I → X) (x : I → A) :=
  Cycle B s x ∧ ∑ i, x i * (w (s i) : A) = 1

/-- Least size of a finite family representing the orientation, with
duplicate simplices permitted. For minima all zero terms can be omitted. -/
def Least (B : Matrix X F ℤ) (w : X → ℤ) (A : Type) [Ring A] (N : ℕ) :=
  (∃ (s : Fin N → X) (x : Fin N → A), Fundamental B w s x) ∧
  ∀ {I : Type} [Fintype I] (s : I → X) (x : I → A), Fundamental B w s x → N ≤ Fintype.card I

def Lower (B : Matrix X F ℤ) (w : X → ℤ) (A : Type) [Ring A] [Norm A] (c : ℝ) :=
  ∀ {I : Type} [Fintype I] (s : I → X) (x : I → A), Fundamental B w s x → c ≤ ∑ i, ‖x i‖

def Optimum (B : Matrix X F ℤ) (w : X → ℤ) (A : Type) [Ring A] [Norm A] (c : ℝ) :=
  Lower B w A c ∧ ∃ (I : Type) (_inst : Fintype I) (s : I → X) (x : I → A),
    Fundamental B w s x ∧ ∑ i, ‖x i‖ = c

end BoundaryMinors
