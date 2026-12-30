module

public import Proofs.HaarChoose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

variable {m n : ℕ}

def coords (e : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) :=
  Submodule.span ℝ (Set.range fun i : I => e i)

variable (e : OrthonormalBasis (Fin n) ℝ E)
include e

omit [FiniteDimensional ℝ E] in
theorem coords_mem {I : Finset (Fin n)} {i} (hi : i ∈ I) : e i ∈ coords e I :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,hi⟩,rfl⟩)

omit [FiniteDimensional ℝ E] in
theorem coords_dim (I : Finset (Fin n)) : finrank ℝ (coords e I) = I.card := by
  have hh : LinearIndependent ℝ (fun i : I => e i) :=
    e.orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [coords,finrank_span_eq_card hh,Fintype.card_coe]

omit [FiniteDimensional ℝ E] in
theorem target_exists (hm : m ≤ n) : ∃ B : Submodule ℝ E, finrank ℝ B=m := by
  have hh : LinearIndependent ℝ (fun i : Fin m => e (Fin.castLE hm i)) :=
    e.orthonormal.linearIndependent.comp _ (Fin.castLE_injective hm)
  exact ⟨_,(finrank_span_eq_card hh).trans (Fintype.card_fin m)⟩

omit e in
theorem frame_orth (B : Submodule ℝ E) (i j : Fin (finrank ℝ B)) :
    ⟪frame B i,frame B j⟫ = if i=j then 1 else 0 := by
  split
  next h => rw [h,real_inner_self_eq_norm_sq,frame_unit,one_pow]
  next h => exact (stdOrthonormalBasis ℝ B).orthonormal.inner_eq_zero h

def raw (B : Submodule ℝ E) (T : Rot E) : Matrix (Fin (finrank ℝ B)) (Fin n) ℂ :=
  of fun i j => (⟪frame B i,act T (e j)⟫:ℂ)

theorem raw_ortho (B : Submodule ℝ E) (T : Rot E) : raw e B T*(raw e B T)ᴴ=1 := by
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,raw,of_apply,Complex.star_def,Complex.conj_ofReal,
    ←Complex.ofReal_mul,←Complex.ofReal_sum]
  have hw (l : Fin n) : ⟪frame B i,act T (e l)⟫ = ⟪act T⁻¹ (frame B i),e l⟫ := by
    rw [act_adj,inv_inv]
  have hv (l : Fin n) : ⟪frame B j,act T (e l)⟫ = ⟪e l,act T⁻¹ (frame B j)⟫ := by
    rw [real_inner_comm,act_adj]
  simp_rw [hw,hv]
  rw [e.sum_inner_mul_inner,inner_act,frame_orth,Matrix.one_apply]
  split <;> simp


end Haar

end ManovaMoments
