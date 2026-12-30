module
public import Proofs.Numerals

public import Proofs.Pricing

/-! The interference convention for a signed output. The expectation of the
sign is the inner product of two unit states, each produced in q queries.
This is the two-branch swap test, with deterministic direct sums for
coherent control. A usual signed projective measurement corresponds to a
pair differing by the sign reflection at the end. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X]

def signed (p F : Vec X) : Vec X := fun x => p x * F x

def cohValid (enc : X → Cube A) (τ : Vec X) (z : ℝ) (P : MetricForm X) :=
  (∀ v,(dot τ v)^2 ≤ P (ray v)) ∧ ∀ i v,z^2 * P (ray (toggle enc i v)) ≤ P (ray v)

def cohValue (enc : X → Cube A) (τ : Vec X) (z : ℝ) :=
  sInf {c | ∃ P,cohValid enc τ z P ∧ c = P 1}

def biasRate (enc : X → Cube A) (τ : Vec X) (r : ℝ) :=
  sInf {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-r) * Real.sqrt (cohValue enc τ z)}

def Interfere (enc : X → Cube A) (n q : ℕ) (f : Word X n → ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (u v : Cube (Fin n × A) → Vec W),
    Pure (Fin n × A) W q u ∧ Pure (Fin n × A) W q v ∧
    ∀ x,f x = dot (u (input enc x)) (v (input enc x))

attribute [local instance] DirectProduct.twoAtLeastTwo in
def priorBias (enc : X → Cube A) (τ : Vec X) (r : ℝ) : Bounds :=
  fun n => {a | ∃ f,Interfere enc n ⌈r*n/2⌉₊ f ∧ a ≤ payoff τ f}

attribute [local instance] DirectProduct.twoAtLeastTwo in
def worstBias (enc : X → Cube A) (F : Vec X) (r : ℝ) : Bounds :=
  fun n => {a | ∃ f,Interfere enc n ⌈r*n/2⌉₊ f ∧ ∀ x,a ≤ (∏ i,F (x i))*f x}

def uniformLaw (X : Type) [Fintype X] : Vec X := fun _ => (Fintype.card X : ℝ)⁻¹

def inputSymmetry (enc : X → Cube A) (F : Vec X) (σ : Equiv.Perm X) :=
  (∃ c : ℝ,c*c = 1 ∧ ∀ x,F (σ x) = c * F x) ∧
  ∀ i : A, ∃ j : A,∃ b : ℝ,b*b = 1 ∧ ∀ x,phase (enc (σ x)) (some i) = b * phase (enc x) (some j)

def symmetric (enc : X → Cube A) (F : Vec X) :=
  ∀ x y,∃ σ : Equiv.Perm X, inputSymmetry enc F σ ∧ σ x = y

def Decision (enc : X → Cube A) (n q : ℕ) (f : Word X n → ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (u : Cube (Fin n × A) → Vec W) (o : W → ℝ),
    Pure (Fin n × A) W q u ∧ (∀ i,o i*o i=1) ∧
    ∀ x,f x = ∑ i,o i*(u (input enc x) i)^2

end DirectProduct
