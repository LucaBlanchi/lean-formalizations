module

public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace ZeroSeminorm.Encoding

open Finset
abbrev Rows := ℕ → ℕ → ℤ
abbrev Point := ℤ → ℕ → ℤ × ℤ

/-- At stage j, rows are always truncated to columns 0 through j.
The strip width is num j divided by 1 + den j. -/
structure Data where
  R : ℕ → ℕ
  u : Rows
  r : Rows
  num : ℕ → ℕ
  den : ℕ → ℕ

def dot (v : Rows) (j : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range (j+1), v j i * f i

def margin (D : Data) (v : Rows) (j : ℕ) :=
  ∑ i ∈ range (j+1), |v j i| * (1 + (j:ℤ)*D.R i)

def shift (k : ℤ) (x : Point) : Point := fun t => x (t+k)
def primary (x : Point) (t : ℤ) (i : ℕ) := (x t i).1
def height (x : Point) (t : ℤ) (i : ℕ) := (x t i).2

def bound (D : Data) (x : Point) (j : ℕ) (a b : ℤ) :=
  ((D.den j:ℤ)+1)*|∑ t ∈ Ico a b, dot D.u j (primary x t)| ≤
    D.num j * (b-a) + ((D.den j:ℤ)+1)*margin D D.u j

def valid (D : Data) (x : Point) (t : ℤ) (j : ℕ) :=
  |primary x t j| ≤ D.R j ∧ |height x t j| ≤ margin D D.r j ∧
  height x (t+1) j - height x t j = dot D.r j (primary x t)

def space (D : Data) := {x : Point | (∀ t j, valid D x t j) ∧ ∀ j a b, a ≤ b → bound D x j a b}

def capture (n : ℕ) (x z : Point) :=
  (∀ t ∈ Ico (0:ℤ) n, ∀ i ∈ range n, primary x t i = primary z t i) ∧
  ∀ t ∈ Icc (0:ℤ) n, ∀ i ∈ range n, height x t i = height z t i

def test (D : Data) (n : ℕ) (z : Point) :=
  (∀ t ∈ Ico (0:ℤ) n, ∀ j ∈ range n, valid D z t j) ∧
  (∀ j ∈ range n, |height z n j| ≤ margin D D.r j) ∧
  ∀ j ∈ range n, ∀ a ∈ Icc (0:ℤ) n, ∀ b ∈ Icc a n, bound D z j a b

def decision (D : Data) (n : ℕ) (z : Point) : Decidable (test D n z) := by
  unfold test valid bound
  infer_instance

def accepts (D : Data) (n : ℕ) (z : Point) : Bool := @decide _ (decision D n z)

def eval (v : Rows) (j : ℕ) (y : ℕ → ℝ) :=
  ∑ i ∈ range (j+1), (v j i : ℝ) * y i

def body (D : Data) := {y : ℕ → ℝ | ∀ j, |y j| ≤ D.R j ∧ eval D.r j y = 0 ∧
                                      ((D.den j:ℝ)+1) * |eval D.u j y| ≤ D.num j}

end ZeroSeminorm.Encoding
