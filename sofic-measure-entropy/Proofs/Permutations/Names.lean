module
public import Proofs.Resolution

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

structure Test (G : Type) where
  win : Finset G
  depth : ℕ
  tol : ℝ
  pos : 0 < tol

def agrees (π : ∀ p, A → B p) (F : Finset G) (p : ℕ) (x y : G → A) : Prop :=
  ∀ g ∈ F, π p (x g) = π p (y g)

/-- The finite-prefix uniformity of a compact shift. -/
structure Compatible (π : ∀ p, A → B p) (d : (G → A) → (G → A) → ℝ) : Prop where
  zero : ∀ x, d x x = 0
  nested : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y
  separated : ∀ p, ∃ ε : ℝ, 0 < ε ∧ ∀ x y, d x y < ε → π p (x 1) = π p (y 1)
  small : ∀ ε : ℝ, 0 < ε → ∃ (F : Finset G) (p : ℕ), ∀ x y,
    agrees π F p x y → d x y < ε

def freq (φ : V → G → A) (C : Set (G → A)) : ℝ :=
  ((univ.filter fun v => φ v ∈ C).card : ℝ) / Fintype.card V

def Good (π : ∀ p, A → B p) (μ : Set (G → A) → ℝ) (t : Test G) (φ : V → G → A) : Prop :=
  ∀ C : Set (G → A), (∀ x y, agrees π t.win t.depth x y → (x ∈ C ↔ y ∈ C)) →
    |freq φ C - μ C| ≤ t.tol

def name (σ : G →* Perm V) (f : V → A) (v : V) (g : G) := f (σ g v)

def words (π : ∀ p, A → B p) (μ : Set (G → A) → ℝ) (p : ℕ)
    (t : Test G) (σ : G →* Perm V) : Finset (V → B p) :=
  univ.filter fun w => ∃ f : V → A, Good π μ t (name σ f) ∧ π p ∘ f = w

def models (π : ∀ p, A → B p) (d : (G → A) → (G → A) → ℝ) (μ : Set (G → A) → ℝ)
    (t : Test G) (σ : G →* Perm V) (ε : ℝ) (S : Finset (V → G → A)) : Prop :=
  (∀ φ ∈ S, Good π μ t φ ∧ ∀ g ∈ t.win,
    ∑ v, d (φ (σ g v)) (fun h => φ v (h*g)) ^ 2 ≤ t.tol^2 * Fintype.card V) ∧
  ∀ φ ∈ S, ∀ ψ ∈ S, φ ≠ ψ → ∃ v, ε ≤ d (φ v) (ψ v)

def exactRate (π : ∀ p, A → B p) (μ : Set (G → A) → ℝ)
    {W : ℕ → Type} [∀ i, Fintype (W i)] (σ : ∀ i, G →* Perm (W i)) : EReal :=
  ⨆ p, ⨅ t, limsup (fun i => rate (Fintype.card (W i)) (words π μ p t (σ i)).card) atTop

def pack (π : ∀ p, A → B p) (d : (G → A) → (G → A) → ℝ) (μ : Set (G → A) → ℝ)
    (ε : ℝ) (t : Test G) (σ : G →* Perm V) : EReal :=
  ⨆ S, ⨆ (_ : models π d μ t σ ε S), rate (Fintype.card V) S.card

def entropy (π : ∀ p, A → B p) (d : (G → A) → (G → A) → ℝ) (μ : Set (G → A) → ℝ)
    {W : ℕ → Type} [∀ i, Fintype (W i)] (σ : ∀ i, G →* Perm (W i)) : EReal :=
  ⨆ ε : Set.Ioi (0 : ℝ), ⨅ t, limsup (fun i => pack π d μ ε.val t (σ i)) atTop


end Names

end SoficEntropy.Permutations
