module

public import Proofs.Betti

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open Module

theorem pairing (A : X.Subcomplex) (α : homology K A m) (d : ℕ) (hd : d ≤ m) :
    ∃ B : Cohomology K X d →ₗ[K] ((homology K A (m-d) →ₗ[K] K) →ₗ[K] K),
      finrank K B.range = finrank K (capImage A α d) ∧
      (∀ l : homology K A (m-d) →ₗ[K] K,
        ∃ w : ModBoundaries K A (m-d) →ₗ[K] K, w.comp (homology K A (m-d)).subtype = l) ∧
      (∀ v : X _⦋m-d⦌ → K, Closed K v → (∀ x ∈ A.obj _, v x = 0) →
        ∃ w : ModBoundaries K A (m-d) →ₗ[K] K, ∀ x, w (classOf K A x) = v x) ∧
      ∀ (c : Chains K X m), (relations K A m).mkQ c = α.val →
      ∀ (a : cocycles K X d) (w : ModBoundaries K A (m-d) →ₗ[K] K),
      B ((coboundaries K X d).mkQ a) (w.comp (homology K A (m-d)).subtype) =
        ∑ j : c.support, (c j * a.val (front d j.val)) * w (classOf K A (back (m-d) j.val)) := by
  obtain ⟨f,hf,hr⟩ := descends A α d hd
  let g := (homology K A (m-d)).subtype.comp f
  let B := (Dual.eval K (homology K A (m-d))).comp f
  have he : B.ker = g.ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    unfold B g
    rw [LinearMap.comp_apply,LinearMap.comp_apply,
      map_eq_zero_iff _ (Module.eval_apply_injective K),
      map_eq_zero_iff _ (Submodule.subtype_injective _)]
  refine ⟨B, ?_, fun l => l.exists_extend, ?_, ?_⟩
  · have hg : g.range = capImage A α d := by rw [LinearMap.range_comp]; exact hr
    rw [← hg]
    exact ((LinearMap.quotKerEquivRange B).symm.trans
      ((Submodule.quotEquivOfEq _ _ he).trans (LinearMap.quotKerEquivRange g))).finrank_eq
  · intro v hv hA
    have hl : relations K A (m-d) ≤ (Finsupp.linearCombination K v).ker := by
      refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x,hx,rfl⟩
        rw [SetLike.mem_coe,LinearMap.mem_ker,Finsupp.linearCombination_single,one_smul,hA _ hx]
      · rintro _ ⟨x,rfl⟩
        rw [SetLike.mem_coe,LinearMap.mem_ker,boundary,map_sum]
        simp only [map_smul,Finsupp.linearCombination_single,one_smul]
        exact hv x
    refine ⟨(relations K A (m-d)).liftQ _ hl,fun x => ?_⟩
    change Finsupp.linearCombination K v (Finsupp.single x 1) = _
    rw [Finsupp.linearCombination_single,one_smul]
  · intro c hc a w
    change w (f ((coboundaries K X d).mkQ a)).val = _
    rw [hf c hc]
    change w (∑ j : c.support, (c j * a.val (front d j.val)) • classOf K A (back (m-d) j.val)) = _
    simp only [map_sum,map_smul,smul_eq_mul]

end
end CapVolume
