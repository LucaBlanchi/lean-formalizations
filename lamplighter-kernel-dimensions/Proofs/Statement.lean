module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public noncomputable section

namespace LampKernel

open scoped ComplexInnerProductSpace
open Classical

abbrev Lamp := ℤ →₀ ZMod 2
abbrev Word := FreeGroup (Fin 3) →₀ ℤ

/-- Shift of a finitely supported lamp vector by z ∈ ℤ. -/
def shift (z : ℤ) (u : Lamp) := Finsupp.equivMapDomain (Equiv.addLeft z) u

/-- The quotient by a central involution is the restricted wreath product
(C₂ × C₂) ≀ ℤ, specified explicitly by its multiplication law. -/
def CentralExtension (G : Type) [Group G] : Prop :=
  ∃ (c : G) (π : G → Lamp × Lamp × ℤ), c ≠ 1 ∧ c * c = 1 ∧
    (∀ g, c * g = g * c) ∧ Function.Surjective π ∧
    (∀ g h, π (g * h) =
      ((π g).1 + shift (π g).2.2 (π h).1,
       (π g).2.1 + shift (π g).2.2 (π h).2.1, (π g).2.2 + (π h).2.2)) ∧
    ∀ g, π g = (0,0,0) ↔ g = 1 ∨ g = c

variable {G : Type} [Group G]

/-- Left convolution by the image of an integral group ring element. -/
def InKernel (T : Word) (φ : FreeGroup (Fin 3) →* G) (u : lp (fun _ : G => ℂ) 2) : Prop :=
  ∀ h : G, T.sum (fun g z => (z : ℂ) * u ((φ g)⁻¹ * h)) = 0

/-- The vector v is the orthogonal projection of the point mass at the
identity onto the convolution kernel. Its value at 1 is the trace. -/
def HasDimension (T : Word) (φ : FreeGroup (Fin 3) →* G) (x : ℝ) : Prop :=
  ∃ v : lp (fun _ : G => ℂ) 2, InKernel T φ v ∧
    (∀ w, InKernel T φ w → ⟪w,v⟫ = ⟪w,lp.single 2 (1 : G) (1 : ℂ)⟫) ∧ v 1 = (x : ℂ)

variable {I : Type} [Fintype I]

/-- Matrix convolution on finitely many copies of ℓ²(G). -/
def InMatrixKernel (M : I → I → Word) (φ : FreeGroup (Fin 3) →* G)
    (u : I → lp (fun _ : G => ℂ) 2) : Prop :=
  ∀ (i : I) (h : G), (∑ j, (M i j).sum (fun g z => (z : ℂ) * u j ((φ g)⁻¹ * h))) = 0

/-- v i is the projection of δ₁ in coordinate i onto the matrix kernel.
The sum of the diagonal entries of these projected vectors is its dimension. -/
def HasMatrixDimension (M : I → I → Word) (φ : FreeGroup (Fin 3) →* G) (r : ℝ) : Prop :=
  ∃ v : I → I → lp (fun _ : G => ℂ) 2,
    (∀ i, InMatrixKernel M φ (v i)) ∧
    (∀ i w, InMatrixKernel M φ w →
      (∑ j, ⟪w j,v i j⟫) = ⟪w i,lp.single 2 (1 : G) (1 : ℂ)⟫) ∧
    (∑ i, v i i 1) = (r : ℂ)

end LampKernel
