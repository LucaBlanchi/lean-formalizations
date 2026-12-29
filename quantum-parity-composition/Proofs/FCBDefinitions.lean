module
public import Proofs.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fourier tests at levels at least the number of bits, written in moment coordinates. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q t : ℕ}


def letter (x : Cube A) : Option A → ℝ
  | none => 1
  | some i => sign (x i)

def word (l : List (Option A)) (x : Cube A) := (l.map (letter x)).prod

def runWord (D : Option A → Op H) (l : List (Option A)) (v : Vec H) :=
  l.foldr (fun i z => D i z) v

def contractive (D : Option A → Op H) :=
  ∀ i w, inner (D i w) (D i w) ≤ inner w w

/-- For levels t ≥ card A every character occurs as a word. The values of
a Fourier test therefore specify a unique real functional on the cube.
Here it is represented by its signed masses, without normalizing the
endpoints, since the ratio is unchanged by a common rescaling. -/
def fcbLE (p : Vec (Cube A)) (t : ℕ) (r : ℝ) :=
  ∀ (H : Type) (_ : Fintype H) (u v : Vec H) (D : Option A → Op H)
    (μ : Vec (Cube A)), contractive D → inner u u = inner v v → 0 < inner v v →
    (∀ l : List (Option A), l.length = t → inner u (runWord D l v) = inner μ (word l)) →
    |inner μ p| ≤ r * inner v v

end ParityComposition
