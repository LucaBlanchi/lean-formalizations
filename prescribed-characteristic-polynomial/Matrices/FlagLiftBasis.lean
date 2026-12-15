module

public import Matrices.FlagLift
public import Matrices.FlagCoordinateSplit
public import Matrices.FrameIntBasis

@[expose] public section


namespace Matrices
open Submodule Module
noncomputable section
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Γ : Submodule ℤ E} {W : ℕ → Submodule ℝ E} {m : Fin r → ℕ}

structure FlagLifts (F : FlagFrames Γ W m) where
  y : BlockIndex m → E
  X : FlagShears m
  integral : ∀ i, y i ∈ Γ
  level : ∀ i, y i ∈ W (i.1.val+1)
  diag : ∀ i j, (layerAt W i).orthogonalProjectionOnto (y ⟨i,j⟩) = F.v i j
  cube : ∀ a i j, X a i j ∈ Set.Ico (0 : ℝ) 1
  proj : ∀ i k (h : i < k) j, (layerAt W i).orthogonalProjectionOnto (y ⟨k,j⟩) =
    ∑ a, X ⟨(i,k),h⟩ a j • F.v i a

theorem flagLifts_nonempty (F : FlagFrames Γ W m) : Nonempty (FlagLifts F) := by
  choose y hy hm hd ht using F.lift
  choose t tc te using ht
  exact ⟨⟨fun i => y i.1 i.2,fun p => Matrix.of (fun a j => t p.val.2 j p.val.1 p.property a),
    fun i => hy _ _,fun i => hm _ _,hd,fun p a j => tc _ j _ p.property a,
    fun i k h j => te k j i h⟩⟩

namespace FlagLifts
variable {F : FlagFrames Γ W m} (L : FlagLifts F)

theorem lower (i k : Fin r) (h : k < i) (j : Fin (m k)) :
    (layerAt W i).orthogonalProjectionOnto (L.y ⟨k,j⟩) = 0 :=
  flagLayer_zero _ _ (F.mono (show k.val+1 ≤ i.val from h) (L.level ⟨k,j⟩))

theorem prefix_span (a : ℕ) (ha : a ≤ r) :
    span ℤ (L.y '' {i | i.1.val < a}) = Γ ⊓ (W a).restrictScalars ℤ := by
  induction a with
  | zero => simp [F.start]
  | succ a ih =>
    let i : Fin r := ⟨a,ha⟩
    let s := {j : BlockIndex m | j.1.val < a+1}
    let Y := span ℤ (L.y '' s)
    let p := (layerAt W i).orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ
    have hle : Y ≤ Γ ⊓ (W (a+1)).restrictScalars ℤ := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact ⟨L.integral _,F.mono (Nat.succ_le_of_lt hj) (L.level j)⟩
    refine le_antisymm hle fun x hx => ?_
    have hp : p x ∈ Y.map p := by
      have hpx : p x ∈ span ℤ (Set.range (F.v i)) := by
        rw [F.intspan]
        exact ⟨x,hx,rfl⟩
      refine (span_le.mpr ?_ : span ℤ (Set.range (F.v i)) ≤ Y.map p) hpx
      rintro _ ⟨j,rfl⟩
      exact ⟨L.y ⟨i,j⟩,subset_span ⟨⟨i,j⟩,Nat.lt_succ_self _,rfl⟩,L.diag i j⟩
    obtain ⟨z,hz,he⟩ := hp
    have hdiff := (Γ ⊓ (W (a+1)).restrictScalars ℤ).sub_mem hx (hle hz)
    have hzero : (layerAt W i).orthogonalProjectionOnto (x-z) = 0 := by
      change p (x-z) = 0
      rw [map_sub,he,sub_self]
    have hsub := flagLayer_remainder (W i.val) (W (i.val+1)) (F.mono (Nat.le_succ _)) hdiff.2
    rw [hzero,Submodule.coe_zero,sub_zero] at hsub
    have hm : x-z ∈ span ℤ (L.y '' {j | j.1.val < a}) := by
      rw [ih (by omega)]
      exact ⟨hdiff.1,hsub⟩
    have hy : x-z ∈ Y := span_mono (Set.image_mono
      (show {j : BlockIndex m | j.1.val < a} ⊆ s from fun _ hj => Nat.lt_succ_of_lt hj)) hm
    exact sub_add_cancel x z ▸ Y.add_mem hy hz

theorem generate : span ℤ (Set.range L.y) = Γ := by
  have he : {i : BlockIndex m | i.1.val < r} = Set.univ := Set.eq_univ_of_forall (fun i => i.1.isLt)
  simpa [he,F.last] using L.prefix_span r le_rfl

variable (hs : span ℝ (Γ : Set E) = ⊤) (hd : finrank ℝ E = ∑ i, m i)
include hs hd in
theorem independent : LinearIndependent ℝ L.y := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · rw [← hs]
    apply span_le.mpr
    conv_lhs => rw [← L.generate]
    exact span_le_restrictScalars ℤ ℝ _
  · rw [hd]
    exact (Fintype.card_congr (orderedBlockIndex m)).trans (Fintype.card_fin _)

def basis : Basis (BlockIndex m) ℤ Γ := frameIntBasis (L.independent hs hd) L.generate

@[simp] theorem basis_apply (i : BlockIndex m) : (L.basis hs hd i : E) = L.y i :=
  frameIntBasis_apply _ _ _

end FlagLifts
end
end Matrices
