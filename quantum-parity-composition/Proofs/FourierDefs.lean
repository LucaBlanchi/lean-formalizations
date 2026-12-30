module
public import Proofs.Numerals
public import Proofs.FCBDefinitions
public import Proofs.CodeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fourier form of the tests, with normalized endpoints. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] {q r j : ℕ}


open scoped symmDiff

def supportWord : List (Option A) → Finset A
  | [] => ∅
  | none :: l => supportWord l
  | some i :: l => {i} ∆ supportWord l

attribute [local instance] ParityComposition.twoAtLeastTwo in
def coeff (p : Vec (Cube A)) (s : Finset A) :=
  inner (Code.mask s) p / 2^Fintype.card A

def FourierBound (p : Vec (Cube A)) (t : ℕ) (r : ℝ) :=
  ∀ (H : Type) (_ : Fintype H) (u v : Vec H) (D : Option A → Op H) (c : Finset A → ℝ),
    contractive D → inner u u = 1 → inner v v = 1 →
    (∀ l : List (Option A), l.length = t → inner u (runWord D l v) = c (supportWord l)) →
    |∑ s, coeff p s * c s| ≤ r

end ParityComposition
