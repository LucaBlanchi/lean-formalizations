module

public import Proofs.BinaryCycle
public import Proofs.BinaryMixCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}


open scoped Kronecker Fin.CommRing

theorem pack_sign {c : Fin (2*m+1) → Word} (hc : Pack r c) (k) (hk : k<r) (b)
    (x y : Cube (2*m+1)) :
    let a := (2^m:ℂ)⁻¹ * ∑ i, (c i k:ℂ) * mixed i b x y
    a = 1 ∨ a = -1 := by
  obtain ⟨i,hi,hu⟩ := hc.sign _ hk
  dsimp only
  rw [sum_eq_single i]
  · have hn : (2^m:ℂ) ≠ 0 := by positivity
    rcases hi with h|h <;> rcases mixed_sign i b x y with he|he <;> simp [h,he,hn]
  · intro j _ hj
    rw [hu _ hj,Int.cast_zero,zero_mul]
  simp

theorem hadamard_sign [NeZero r] {c : Fin (2*m+1) → Word} (hc : Pack r c)
    (u v : Fin (2*r) × Cube (2*m+1)) :
    hadamard (cycle (2*r)) r c u v = 1 ∨ hadamard (cycle (2*r)) r c u v = -1 := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  have hr : r ≤ 2*r := by omega
  simp only [hadamard,Matrix.smul_apply,smul_eq_mul,mix_design,Matrix.add_apply,
    Matrix.sum_apply,kronecker_apply,wave_entry _ hr,wave_back _ hr]
  by_cases h : (j-i).val < r
  · have he : ¬(Fin.rev (j-i)).val < r := by rw [Fin.val_rev];omega
    simp only [h,he,↓reduceIte,zero_mul,sum_const_zero,add_zero]
    exact pack_sign hc _ h _ x y
  have he : (Fin.rev (j-i)).val < r := by rw [Fin.val_rev];omega
  simp only [h,he,↓reduceIte,zero_mul,sum_const_zero,zero_add]
  exact pack_sign hc _ he _ x y

structure Flat (A : Mat ι) : Prop where
  sign : ∀ i j, A i j = 1 ∨ A i j = -1
  energy : A*Aᴴ=(Fintype.card ι:ℂ) • 1
  fast : Circuit A (400*(1+Nat.log 2 (Fintype.card ι))*Fintype.card ι)

theorem supply [NeZero r] (hr : r ≤ 4^k) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Fintype.card I = 16*4^k*r ∧
      ∃ A : Mat I, Flat A := by
  obtain ⟨c,hc⟩ := segments hr
  let I := Fin (2*r) × Cube (2*(k+1)+1)
  refine ⟨I,inferInstance,inferInstance,?_,hadamard (cycle (2*r)) r c,hadamard_sign hc,?_,
    hadamard_cost (show r ≤ 2*r by omega) c⟩
  · rw [Fintype.card_prod,Fintype.card_fin,cube_card,pow_succ,pow_mul,pow_succ]
    ring
  rw [hadamard_energy _ (cycle_unit _) _ hc,Fintype.card_prod,Fintype.card_fin,cube_card]
  push_cast
  rfl


end Binary

end ManovaMoments
