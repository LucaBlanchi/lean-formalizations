module

public import Proofs.BundlePaths
public import Proofs.BundlePush

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open CategoryTheory Module
namespace Tower

variable {Y : SSet.{u}} {N D s i j : ℕ}


theorem lifts (K : Type v) [Field K] (Y : SSet.{u}) (d : ℕ) :
    ∃ L : Cohomology K Y d →ₗ[K] cocycles K Y d, ∀ b,
      (coboundaries K Y d).mkQ (L b) = b := by
  obtain ⟨L,hL⟩ := LinearMap.exists_rightInverse_of_surjective _
    (Submodule.range_mkQ (coboundaries K Y d))
  exact ⟨L, fun b => DFunLike.congr_fun hL b⟩

theorem inside (A : X.Subcomplex) (α : homology R A m) (β : homology R A n)
    (p : CapPath R A t α β) (he : e ≤ m) (hq : m-e ≤ n)
    (a : cocycles R X (n-(m-e))) :
    evalCap A (representative A β) a (m-e) ∈ capImage A α e := by
  obtain ⟨b,hb⟩ := caps_inside A α β p hq a
  have reindex : ∀ l, l = e → ∀ w : cocycles R X l,
      evalCap A (representative A α) w (m-e) ∈ capImage A α e := by
    rintro _ rfl w
    exact LinearMap.mem_range.mpr ⟨_,rfl⟩
  rw [← hb]
  exact reindex _ (by omega) b

theorem rank (T : Tower X K N D s) (f : X ⟶ Y)
    (h : T.Independent f) (I : Finset ℕ) (he : e ≤ N-i*D)
    (hI : ∀ j ∈ I, i ≤ j ∧ j ≤ s ∧ N-i*D-e ≤ N-j*D ∧
        N-j*D-(N-i*D-e) ≤ N-s*D) :
    ∑ j ∈ I, finrank K (Cohomology K Y (N-j*D-(N-i*D-e))) ≤
      finrank K (capImage ⊥ (T.C i) e) := by
  let q := N-i*D-e
  let r (j : I) := N-j.val*D-q
  choose L hL using lifts K Y
  let U := (j : I) → Cohomology K Y (r j)
  let a (j : I) := (pull K f (r j)).comp ((L (r j)).comp
    (LinearMap.proj j : U →ₗ[K] Cohomology K Y (r j)))
  let φ (j : I) := (readBack ⊥ (representative ⊥ (T.C j.val)) q).comp
    ((word (representative ⊥ (T.C j.val)) (r j)).comp (a j))
  let F : U →ₗ[K] capImage ⊥ (T.C i) e := (∑ j, φ j).codRestrict _ (by
    intro w
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨hij,hj,hq,_⟩ := hI j.val j.property
    exact inside ⊥ (T.C i) (T.C j.val) (T.path hij hj) he hq (a j w))
  have hi : Function.Injective F := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro w hw
    have hz : (∑ j, φ j) w = 0 := congrArg Subtype.val hw
    rw [LinearMap.sum_apply] at hz
    have hb := h q I (fun j hj => (hI j hj).2) (fun j => L (r j) (w j))
      (fun j => a j w) (fun _ _ => rfl) hz
    funext j
    exact (hL _ (w j)).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr (hb j))
  have := capImage_finite ⊥ (T.C i) e
  have : Module.Finite K U := Module.Finite.of_injective F hi
  have : ∀ j : I, Module.Finite K (Cohomology K Y (r j)) := fun j =>
    Module.Finite.of_surjective (LinearMap.proj j : U →ₗ[K] Cohomology K Y (r j))
      (LinearMap.proj_surjective j)
  have hf (j : I) : Module.Free K (Cohomology K Y (r j)) := by infer_instance
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  change finrank K ((j : I) → Cohomology K Y (r j)) ≤ _ at hl
  rw [finrank_pi_fintype] at hl
  rw [sum_subtype I (fun _ => Iff.rfl)]
  exact hl

end Tower

end
end CapVolume
