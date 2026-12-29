module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Bernoulli masks and normalized Gram matrices. -/
@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix
open scoped Matrix.Norms.L2Operator

abbrev Mat (ι : Type) := Matrix ι ι ℂ
abbrev Bits (ι : Type) := ι → Bool

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def prob (p : ℝ) (b : Bool) := if b then p else 1-p
def mass (p : ℝ) (b : Bits ι) : ℝ := ∏ i, prob p (b i)
def mean (p : ℝ) (f : Bits ι → ℂ) := ∑ b, (mass p b:ℂ) * f b

def bit (p : ℝ) (x : Bool) : ℂ := if x then (1:ℂ)-p else -p

def mask (p : ℝ) (b : Bits ι) : Mat ι := diagonal (fun i => bit p (b i))

def energy (A : Mat ι) : ℝ := ∑ i, ∑ j, ‖A i j‖^4

def Alternating (p : ℝ) (A : Mat ι) (r : ℕ) :=
  mean p (fun b => trace ((A * mask p b)^r))

def Flat (γ : ℝ) (P : Mat ι) : Prop :=
  Pᴴ = P ∧ P * P = P ∧ ∀ i, P i i = γ

def off (γ : ℝ) (P : Mat ι) := P - (γ:ℂ) • (1:Mat ι)

def centered (p : ℝ) (P : Mat ι) (r : ℕ) := Alternating p P r
end ManovaMoments
