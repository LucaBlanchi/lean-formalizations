module

public import Proofs.BundleDefs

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


theorem face_naturality (f : X ⟶ Y) (x : X _⦋n+1⦌) (i : ℕ) :
    f.app _ (face i x) = face i (f.app _ x) :=
  CategoryTheory.congr_fun (f.naturality (skip n i).op) x

def pull (K : Type v) [Field K] (f : X ⟶ Y) (d : ℕ) :
    cocycles K Y d →ₗ[K] cocycles K X d where
  toFun b := ⟨fun x => b.val (f.app _ x), by
    intro x
    simp only [face_naturality]
    exact b.property (f.app _ x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem push_respects (f : X ⟶ Y) (c c' : Chains R X m)
    (h : (relations R ⊥ m).mkQ c = (relations R ⊥ m).mkQ c') :
    (relations R ⊥ m).mkQ (Finsupp.mapDomain (f.app _) c) =
    (relations R ⊥ m).mkQ (Finsupp.mapDomain (f.app _) c') := by
  let L : Chains R X m →ₗ[R] Chains R Y m := Finsupp.lmapDomain R R (f.app _)
  have hc : relations R (⊥ : X.Subcomplex) m ≤ (relations R ⊥ m).comap L := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x,hx,rfl⟩
      exact False.elim hx
    · rintro _ ⟨x,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have hp : L (boundary R x) = boundary R (f.app _ x) := by
        simp only [boundary, map_sum, map_smul, L, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, face_naturality]
      rw [hp]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨_,rfl⟩)
  have hh := Submodule.mem_comap.mp (hc ((Submodule.Quotient.eq _).mp h))
  rw [map_sub] at hh
  exact (Submodule.Quotient.eq _).mpr hh

theorem push_volume (f : X ⟶ Y) (α : homology R (⊥ : X.Subcomplex) m)
    (β : homology R (⊥ : Y.Subcomplex) m)
    (h : (relations R ⊥ m).mkQ (Finsupp.mapDomain (f.app _) (representative ⊥ α)) = β.val) :
    volume ⊥ β ≤ volume ⊥ α := by
  classical
  obtain ⟨c,_,he,hv⟩ := reduced ⊥ α
  let z := Finsupp.mapDomain (f.app _) c
  have hz : (relations R ⊥ m).mkQ z = β.val :=
    (push_respects f c _ (he.trans (represents ⊥ α).2.symm)).trans h
  refine le_trans (Nat.sInf_le ⟨z, mem_homology_cycle ⊥ z β hz, hz, rfl⟩) ?_
  rw [← hv]
  exact (card_filter_le _ _).trans ((card_le_card Finsupp.mapDomain_support).trans card_image_le)

end Tower

end
end CapVolume
