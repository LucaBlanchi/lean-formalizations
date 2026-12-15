module

public import Matrices.Sylvester
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public section


namespace Matrices
open Matrix
variable {ι κ : Type*}

def integralBlock (ι κ : Type*) : AddSubgroup (Matrix ι κ ℝ) where
  carrier := {A | ∀ i j, ∃ z : ℤ, (z : ℝ) = A i j}
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  add_mem' := by
    intro A B ha hb i j
    obtain ⟨a,ha⟩ := ha i j
    obtain ⟨b,hb⟩ := hb i j
    exact ⟨a+b, by simp [ha,hb]⟩
  neg_mem' := by
    intro A ha i j
    obtain ⟨a,ha⟩ := ha i j
    exact ⟨-a, by simp [ha]⟩

theorem integralBlock_mul {τ : Type*} [Fintype κ]
    {A : Matrix ι κ ℝ} {B : Matrix κ τ ℝ}
    (ha : A ∈ integralBlock ι κ) (hb : B ∈ integralBlock κ τ) :
    A * B ∈ integralBlock ι τ := by
  intro i j
  choose a he using fun k => ha i k
  choose b hf using fun k => hb k j
  exact ⟨∑ k, a k * b k, by simp [Matrix.mul_apply, he, hf]⟩

theorem sylvester_integral [Fintype ι] [Fintype κ]
    {B : Matrix ι ι ℝ} {C : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (X : Matrix ι κ ℝ) (hx : X ∈ integralBlock ι κ) :
    sylvester B C X ∈ integralBlock ι κ :=
  (integralBlock ι κ).sub_mem (integralBlock_mul hx hc) (integralBlock_mul hb hx)
end Matrices
