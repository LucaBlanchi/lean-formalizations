module

public import Proofs.Kernel
public import Proofs.Normalize

@[expose] public section

namespace ZeroSeminorm

noncomputable section

open Filter Topology Cardinal TopologicalSpace

universe u v
variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]

def incFull (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ)) (h : Exact b ≤ Z) :
    EH b →L[ℝ] Full b Z h :=
  (Boundaries b).liftQL ((fullB b Z h).mkQL.comp (incZ b Z h)) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨x,hx,rfl⟩)

theorem inc_injective (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ))
    (h : Exact b ≤ Z) : Function.Injective (incFull b Z h) := by
  intro u v huv
  obtain ⟨x,rfl⟩ := (Boundaries b).mkQ_surjective u
  obtain ⟨y,rfl⟩ := (Boundaries b).mkQ_surjective v
  change (fullB b Z h).mkQ (incZ b Z h x) = (fullB b Z h).mkQ (incZ b Z h y) at huv
  obtain ⟨w,hw,he⟩ := (Submodule.Quotient.eq _).mp huv
  have hw' : w = x-y := Subtype.ext (congrArg (fun z : Z => z.val) he)
  exact (Submodule.Quotient.eq _).mpr (hw' ▸ hw)

theorem compare_zero (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ))
    (h : Exact b ≤ Z) (u : Full b Z h) (hu : ‖u‖ = 0) :
    ∃ x : EH b, incFull b Z h x = u ∧ ‖x‖ = 0 := by
  obtain ⟨y,rfl⟩ := (fullB b Z h).mkQ_surjective u
  have hy : y ∈ closure (fullB b Z h : Set Z) :=
    (QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure
      (S := (fullB b Z h).toAddSubgroup) (m := y)).mp hu
  have hy0 (t : T) (ht : b t = 0) : y.val t = 0 := by
    let A : Z →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ t).comp Z.subtypeL
    have hc : IsClosed {z : Z | A z = 0} := isClosed_eq A.continuous continuous_const
    refine closure_minimal (s := (fullB b Z h : Set Z)) ?_ hc hy
    rintro z ⟨w,⟨f,hf⟩,rfl⟩
    change w.val t = 0
    rw [← hf,ht,map_zero]
  obtain ⟨L,hL⟩ := fill b.toLinearMap
  have hye : y.val ∈ Exact b := by
    refine ⟨y.val.toLinearMap.comp L, ?_⟩
    intro t
    have h' : b (L (b t)) = b t := hL t
    change y.val (L (b t)) = y.val t
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hy0 _ (by rw [map_sub,h',sub_self]))
  let x : Exact b := ⟨y.val,hye⟩
  refine ⟨(Boundaries b).mkQ x,rfl,?_⟩
  apply (QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure
      (S := (Boundaries b).toAddSubgroup) (m := x)).mpr
  have hi : Isometry (incZ b Z h) := fun _ _ => rfl
  rw [hi.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  exact hy

theorem large_iff (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ))
    (h : Exact b ≤ Z) : Large (Full b Z h) ↔ Large (EH b) := by
  refine ⟨?_,fun H => H.transfer (incFull b Z h) (inc_injective b Z h)⟩
  rintro ⟨x,hx,h0⟩
  choose y hy hy0 using fun r => compare_zero b Z h (x r) (h0 r)
  refine ⟨y,LinearIndependent.of_comp (incFull b Z h).toLinearMap ?_,hy0⟩
  rw [show (incFull b Z h).toLinearMap ∘ y = x from funext hy]
  exact hx

end
end ZeroSeminorm
