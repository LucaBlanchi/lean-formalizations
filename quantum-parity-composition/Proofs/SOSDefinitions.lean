module

public import Proofs.Definitions

/-! Exact two-sided sums of squares. A family of complex-valued
amplitudes may equivalently be split into real and imaginary parts. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

def conjunction (A : Type) (x : Cube A) := decide (x = fun _ => true)

def sos {A : Type} (f : Cube A → Bool) (q : ℕ) :=
  ∀ b : Bool, ∃ (I : Type) (_ : Fintype I) (v : Cube A → Vec I),
    (∀ i, (fun x => v x i) ∈ low A (q+1)) ∧ ∀ x, inner (v x) (v x) = if f x = b then 1 else 0

def sosCost {A : Type} (f : Cube A → Bool) := sInf {q | sos f q}

end ParityComposition
