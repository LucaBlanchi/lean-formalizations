module

public import Proofs.Trace.Base

/-! Invariant closed spans of operator columns and their orthogonal projections. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


abbrev V (n : ℕ) (H : Type u) [NormedAddCommGroup H] := PiLp 2 (fun _ : Fin n => H)

def inj (j : Fin n) : H →L[ℂ] V n H :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin n => H) j)

omit [CompleteSpace H] in
theorem inj_apply (j i : Fin n) (x : H) :
    inj j x i = if i = j then x else 0 := PiLp.single_apply _ _ _ _ _

def diag (n : ℕ) (s : H →L[ℂ] H) : V n H →L[ℂ] V n H :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => s.comp (PiLp.proj 2 _ i))

omit [CompleteSpace H] in
theorem diag_apply (s : H →L[ℂ] H) (x : V n H) (i : Fin n) :
    diag n s x i = s (x i) := rfl

omit [CompleteSpace H] in
theorem diag_inj (s : H →L[ℂ] H) (j : Fin n) (z : H) :
    diag n s (inj j z) = inj j (s z) := by
  ext i
  simp only [diag_apply,inj_apply]
  split <;> simp

theorem diag_inner (s : H →L[ℂ] H) (x y : V n H) :
    ⟪diag n s x,y⟫_ℂ = ⟪x,diag n (star s) y⟫_ℂ := by
  simp only [PiLp.inner_apply,diag_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

variable (a : Mat (Alg A) n m)

def col (j : Fin m) (z : H) : V n H := WithLp.toLp 2 fun i => (a i j).val z

def cols : Submodule ℂ (V n H) :=
  (Submodule.span ℂ {y | ∃ j z, y = col a j z}).topologicalClosure

instance : (cols a).HasOrthogonalProjection :=
  by have : CompleteSpace (cols a) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
     infer_instance

theorem col_mem (j : Fin m) (z : H) : col a j z ∈ cols a :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j,z,rfl⟩)

theorem diag_mem {s : H →L[ℂ] H} (hs : s ∈ A.commutant) {x : V n H} (hx : x ∈ cols a) :
    diag n s x ∈ cols a := by
  suffices cols a ≤ (cols a).comap (diag n s).toLinearMap from this hx
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,z,rfl⟩
    change diag n s (col a j z) ∈ cols a
    convert col_mem a j (s z) using 1
    ext i
    exact DFunLike.congr_fun ((VonNeumannAlgebra.mem_commutant_iff.mp hs)
      (a i j).val (a i j).property).symm z
  · exact (Submodule.isClosed_topologicalClosure _).preimage (diag n s).continuous

def proj : V n H →L[ℂ] V n H := 1 - (cols a).starProjection

theorem proj_apply (x : V n H) : proj a x = x - (cols a).starProjection x := rfl

theorem diag_proj {s : H →L[ℂ] H} (hs : s ∈ A.commutant) (x : V n H) :
    diag n s (proj a x) = proj a (diag n s x) := by
  rw [proj_apply,proj_apply,map_sub]
  congr 1
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (diag_mem a hs ((cols a).starProjection_apply_mem x))
  intro y hy
  rw [← map_sub,diag_inner]
  exact (cols a).starProjection_inner_eq_zero _ _ (diag_mem a (star_mem hs) hy)

theorem proj_col (j : Fin m) (z : H) : proj a (col a j z) = 0 := by
  rw [proj_apply, (cols a).starProjection_eq_self_iff.mpr (col_mem a j z),sub_self]

theorem proj_idem (x : V n H) : proj a (proj a x) = proj a x := by
  conv_lhs => arg 2; rw [proj_apply]
  rw [map_sub]
  suffices proj a ((cols a).starProjection x) = 0 by rw [this,sub_zero]
  rw [proj_apply,(cols a).starProjection_eq_self_iff.mpr
    ((cols a).starProjection_apply_mem x),sub_self]

end CapVolume.Trace
