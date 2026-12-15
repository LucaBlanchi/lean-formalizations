module

public import Matrices.FlagLiftBasis
public import Matrices.FlagQRBlocks
public import Matrices.FrameCovolume

@[expose] public section


namespace Matrices
open Submodule Module Matrix Real
noncomputable section
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Γ : Submodule ℤ E} {W : ℕ → Submodule ℝ E} {m : Fin r → ℕ}

namespace FlagFrames
variable (F : FlagFrames Γ W m)

def logs (i : Fin r) (a : Fin (m i)) := log ‖F.w i a‖
def internal : FlagInternal m := fun i p => F.u i p.val.1 p.val.2
def normal (i : Fin r) (a : Fin (m i)) := ‖F.w i a‖⁻¹ • F.w i a

theorem normal_orthonormal :
    Orthonormal ℝ (fun j : BlockIndex m => (F.normal j.1 j.2 : E)) := by
  constructor
  · intro j
    exact (F.frame j.1).orthonormal_columns.1 j.2
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact inner_right_of_mem_orthogonal (F.mono (show i.val+1 ≤ j.val from hij)
        (F.normal i a).property.1) (F.normal j b).property.2
    · exact (F.frame i).orthonormal_columns.2 (fun he => h (congrArg (Sigma.mk i) he))
    · exact inner_left_of_mem_orthogonal (F.mono (show j.val+1 ≤ i.val from hij)
        (F.normal j b).property.1) (F.normal i a).property.2

theorem normal_entry (i : Fin r) (a b : Fin (m i)) :
    inner ℝ (F.normal i a) (F.v i b) = flagNumericR F.logs F.internal i a b := by
  have he : unitUpper (F.internal i) a b = F.u i a b := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [unitUpper,qrEntry,h,internal]
    · simp [unitUpper,qrEntry,(F.frame i).diag]
    · simp [unitUpper,qrEntry,h.not_gt,h.ne',(F.frame i).lower a b h]
  rw [normal,(F.frame i).normalized_entry,flagNumericR,diagonal_mul,he,
    Function.comp_apply,logs,exp_log (norm_pos_iff.mpr ((F.frame i).nz a)),mul_comm]

def coords (hd : finrank ℝ E = ∑ i, m i) : OrthonormalBasis (BlockIndex m) ℝ E :=
  OrthonormalBasis.mk F.normal_orthonormal
    (F.normal_orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank'
      ((Fintype.card_congr (orderedBlockIndex m)).trans ((Fintype.card_fin _).trans hd.symm))).ge

theorem coords_apply (hd : finrank ℝ E = ∑ i, m i) (i : Fin r) (a : Fin (m i)) :
    F.coords hd ⟨i,a⟩ = (F.normal i a : E) := by simp [coords]

end FlagFrames

namespace FlagLifts
variable {F : FlagFrames Γ W m} (L : FlagLifts F)
def chart := flagQRChart m (F.logs,F.internal,L.X)

theorem coords_matrix (hd : finrank ℝ E = ∑ i, m i) :
    (F.coords hd).toBasis.toMatrix L.y =
      L.chart.submatrix (orderedBlockIndex m) (orderedBlockIndex m) := by
  rw [chart,flagQRChart_blocks _ _ _ (fun _ => 0),flattenBlock_left]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
    F.coords_apply,← (layerAt W i).inner_orthogonalProjectionOnto_eq_of_mem_left]
  change _ = (flagNumericR F.logs F.internal i *
    blockShear (m := m) (fun p => (L.X p,0)) i j) a b
  rcases lt_trichotomy i j with h | rfl | h
  · rw [L.proj i j h,inner_sum,blockShear_upper _ _ _ h,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_smul_right,F.normal_entry,mul_comm]
  · rw [L.diag,F.normal_entry,blockShear_diag,Matrix.mul_one]
  · rw [L.lower _ _ h,inner_zero_right,blockShear_zero _ _ _ h,Matrix.mul_zero,Matrix.zero_apply]

end FlagLifts

namespace FlagLifts
variable {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (∑ i, m i)))} {P : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (∑ i, m i)))} {F : FlagFrames Λ P m}
    (L : FlagLifts F)

theorem matrix_factorization (A : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ)
    (hA : ∀ i j, L.y ((orderedBlockIndex m).symm j) i = A i j) :
    ∃ Q : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) ℝ, Qᵀ * Q = 1 ∧ A = Q * L.chart := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (∑ i, m i))) = (∑ i, m i) := by simp
  let d := EuclideanSpace.basisFun (Fin (∑ i, m i)) ℝ
  let e := (F.coords hd).reindex (orderedBlockIndex m)
  let cols := L.y ∘ (orderedBlockIndex m).symm
  have ht : e.toBasis.toMatrix cols = L.chart := by
    ext i j
    have hh := Matrix.ext_iff.mpr (L.coords_matrix hd) ((orderedBlockIndex m).symm i)
      ((orderedBlockIndex m).symm j)
    simpa [e,cols,Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply] using hh
  refine ⟨d.toBasis.toMatrix e.toBasis,
    (mem_orthogonalGroup_iff' _ ℝ).mp (d.toMatrix_orthonormalBasis_mem_orthogonal e),?_⟩
  rw [← ht,Basis.toMatrix_mul_toMatrix]
  ext i j
  rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
  exact (hA i j).symm

end FlagLifts
end
end Matrices
