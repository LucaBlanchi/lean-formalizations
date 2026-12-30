module

public import Proofs.NoiseSchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

omit [Fintype ι] in
theorem grow_erase (i : S) : Growth (S.erase i.val) S (fun _ : Unit => i.val) := by
  refine ⟨erase_subset _ _,fun _ => i.property,fun _ => notMem_erase _ _,
    fun _ _ _ => Subsingleton.elim _ _,?_⟩
  rw [card_erase_of_mem i.property,Fintype.card_unit]
  have := card_pos.mpr (show S.Nonempty from ⟨i,i.property⟩);omega

omit [Fintype ι] [DecidableEq κ] in
theorem cofactor (F : Matrix κ ι ℂ) (i : S) :
    (gram F S).adjugate i i = (gram F (S.erase i.val)).det := by
  let e := (grow_erase i).relabel
  let u : Unit ⊕ ↥(S.erase i.val) := .inl ()
  have he : (gram F S).adjugate i i = ((gram F S).submatrix e e).adjugate u u := by
    rw [adjugate_submatrix_equiv_self]; rfl
  let B := ((gram F S).submatrix e e).submatrix Sum.inr Sum.inl
  have hh : ((gram F S).submatrix e e).updateRow u (Pi.single u 1) =
      fromBlocks (1:Mat Unit) 0 B (gram F (S.erase i.val)) := by
    ext (a|a) (b|b)
    · cases a; cases b; simp [u]
    · cases a; simp [u]
    · rw [updateRow_ne (by simp [u])]
      rfl
    rw [updateRow_ne (by simp [u])]
    rfl
  rw [he,adjugate_apply,hh,det_fromBlocks_zero₁₂,det_one,one_mul]

omit [Fintype ι] [DecidableEq κ] in
theorem diag_inv (hs : PosDef (gram F S)) (i : S) :
    ((gram F S)⁻¹ i i).re = minor F (S.erase i.val)/minor F S := by
  have ht : PosDef (gram F (S.erase i.val)) := by
    let f : ↥(S.erase i.val) → S := fun j => ⟨j,erase_subset _ _ j.property⟩
    have hh : Injective f :=
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → ι) h)
    exact hs.submatrix hh
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv',cofactor,
    ←minor_real hs,←minor_real ht,←Complex.ofReal_inv,←Complex.ofReal_mul,
    Complex.ofReal_re,div_eq_inv_mul]


end Noise

end ManovaMoments
