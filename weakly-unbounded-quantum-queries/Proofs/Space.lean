module

public import Proofs.Measures

/-! Workspace bounds. A register run never repeats an active address
within a call and uses at most n idle coordinates. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open scoped Classical

def dimension (D : ℕ) (A : Type) : Model A :=
  Mix fun q p => ∃ (W : Type) (_ : Fintype W) (u : Cube A → W → ℝ) (M : Gate W),
    Fintype.card W ≤ D ∧ Run A W q u ∧ (∀ y, M.act (M.act y) = y) ∧
    p = fun x => inner (u x) (M.act (u x))

def routed {W A : Type} [Fintype W] [Fintype A] (p : W → Option A) : Prop :=
  (∀ i j a, p i = some a → p j = some a → i=j) ∧
  Fintype.card {i // p i = none} ≤ Fintype.card A

inductive Register (A W : Type) [Fintype A] [Fintype W] : ℕ → (Cube A → W → ℝ) → Prop
  | start (v : W → ℝ) (hv : inner v v = 1) : Register A W 0 (fun _ => v)
  | free {q v} (h : Register A W q v) (U : Gate W) : Register A W q (fun x => U.act (v x))
  | query {q v} (h : Register A W q v) (p : W → Option A) (hr : routed p) :
      Register A W (q+1) (fun x w => address x (p w) * v x w)

def pureRegister (A : Type) [Fintype A] : Model A :=
  fun q p => ∃ (W : Type) (_ : Fintype W) (u : Cube A → W → ℝ) (M : Gate W),
    Fintype.card W ≤ 2*Fintype.card A ∧ Register A W q u ∧
    (∀ y, M.act (M.act y) = y) ∧ p = fun x => inner (u x) (M.act (u x))

end WeakQueries
