module

public import Proofs.QueryModel

/-! Quadratic-form convention for the optimization in (1). A linear
functional on kernels evaluated on rank-one forms represents a quadratic
form. Only its symmetric part affects these constraints and the price. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

abbrev Kernel (X : Type) := X → X → ℝ
abbrev MetricForm (X : Type) := Kernel X →ₗ[ℝ] ℝ

variable {X Y A : Type} [Fintype X]

def ray (v : Vec X) : Kernel X := fun x y => v x*v y

def toggle (enc : X → Cube A) (i : A) (v : Vec X) (x : X) :=
  phase (enc x) (some i) * v x

def accepted (R : X → Y → Prop) (p : Vec X) (a : Y) (v : Vec X) :=
  ∑ x, if R x a then p x * (v x)^2 else 0

def valid (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (z : ℝ) (P : MetricForm X) :=
  (∀ a v, accepted R p a v ≤ P (ray v)) ∧
  ∀ i v,z^2 * P (ray (toggle enc i v)) ≤ P (ray v)

def value (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (z : ℝ) :=
  sInf {c | ∃ P,valid enc R p z P ∧ c = P 1}

end DirectProduct
