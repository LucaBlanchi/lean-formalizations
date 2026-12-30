module

public import Proofs.Sharp
public import Mathlib.Basic.Complex.Basic

/-! Complex-linear isometries, expectation values and the fixed answer eigenbasis. -/
@[expose] public section
noncomputable section
namespace WeakQueries

section ComplexModels
variable {A W : Type} [Fintype W]

/-- Real part of the Hermitian product. Its diagonal is the squared norm. -/
def overlap (u v : W → ℂ) : ℝ :=
  ∑ i, ((u i).re * (v i).re + (u i).im * (v i).im)

structure UnitaryGate (W : Type) [Fintype W] where
  act : (W → ℂ) →ₗ[ℂ] (W → ℂ)
  preserve : ∀ u v, overlap (act u) (act v) = overlap u v

inductive ComplexRun (A W : Type) [Fintype W] (allowed : (W → Option A) → Prop) :
    ℕ → (Cube A → W → ℂ) → Prop
  | start (v : W → ℂ) (hv : overlap v v = 1) : ComplexRun A W allowed 0 (fun _ => v)
  | free {q v} (h : ComplexRun A W allowed q v) (U : UnitaryGate W) :
      ComplexRun A W allowed q (fun x => U.act (v x))
  | query {q v} (h : ComplexRun A W allowed q v) (p : W → Option A) (hp : allowed p) :
      ComplexRun A W allowed (q+1) (fun x w => (address x (p w) : ℂ) * v x w)

def complexBatch (A W : Type) [Fintype W] (q : ℕ) (v : Cube A → W → ℂ) : Prop :=
  ∃ (u : W → ℂ) (p : W → Path A q) (U : UnitaryGate W), overlap u u = 1 ∧
    ∀ x, v x = U.act (fun i => (phase (p i) x : ℂ) * u i)

def observed (B : ℕ → (Cube A → W → ℂ) → Prop) : Model A :=
  fun q p => ∃ (u : Cube A → W → ℂ) (M : UnitaryGate W),
    B q u ∧ (∀ y, M.act (M.act y) = y) ∧ p = fun x => overlap (u x) (M.act (u x))

def complexStandard (A : Type) : Model A :=
  Mix fun q p => ∃ (W : Type) (_ : Fintype W),
    observed (ComplexRun A W (fun _ => True)) q p

def complexParallel (A : Type) : Model A :=
  Mix fun q p => ∃ (W : Type) (_ : Fintype W), observed (complexBatch A W) q p

def complexDimension (D : ℕ) (A : Type) : Model A :=
  Mix fun q p => ∃ (W : Type) (_ : Fintype W), Fintype.card W ≤ D ∧
    observed (ComplexRun A W (fun _ => True)) q p

def fixedAddress (i : Bool × A) : Option A := if i.1 then some i.2 else none

/-- No mixture, extra workspace, or freedom to change the oracle layout. -/
def complexRegister (A : Type) [Fintype A] : Model A :=
  observed (ComplexRun A (Bool × A) (· = fixedAddress))

end ComplexModels
end WeakQueries
