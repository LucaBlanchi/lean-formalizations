module

public import Proofs.Average

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {m n d : ℕ}

theorem torsion_support (A : X.Subcomplex) (α : homology R A m) (γ : homology R A n)
    (s : ℕ) (p : TorsionPath R A s α γ) : 2 ^ s * volume A γ ≤ volume A α := by
  induction p with
  | nil => simp
  | @cons s m n α β γ h a ha b hb hf _ ih =>
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (binary_factor A α h a ha b hb β hf)

theorem torsion_norm (N : RingSeminorm R) (hN : N 1 = 1)
    (A : X.Subcomplex) (α : homology R A m) (γ : homology R A n)
    (s : ℕ) (p : TorsionPath R A s α γ) :
    2 ^ s * measuredVolume N A γ ≤ measuredVolume N A α := by
  induction p with
  | nil => simp
  | @cons s m n α β γ h a ha b hb hf _ ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (torsion_mass N hN A α h a ha b hb β hf)

end
end CapVolume
