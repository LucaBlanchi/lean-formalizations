module

public import Proofs.Cross.Sector

/-! Injective open pieces of the quotient. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma inverse_open (f : C(X,Y)) (o : IsOpenMap f) {U : Set X} [Nonempty X]
    (h : IsOpen U) (t : Set.InjOn f U) : ContinuousOn (Function.invFunOn f U) (f '' U) := by
  rw [continuousOn_open_iff (o _ h)]
  intro W e
  have g : f '' U ∩ (Function.invFunOn f U) ⁻¹' W = f '' (U ∩ W) := by
    ext y
    constructor
    · rintro ⟨⟨x,u,rfl⟩,q⟩
      exact ⟨x,⟨u,by simpa only [Set.mem_preimage,t.leftInvOn_invFunOn u] using q⟩,rfl⟩
    rintro ⟨x,⟨u,v⟩,rfl⟩
    exact ⟨⟨x,u,rfl⟩,by simpa only [Set.mem_preimage,t.leftInvOn_invFunOn u] using v⟩
  rw [g]
  exact o _ (h.inter e)

lemma patch_image (f : C(X,Y)) (o : IsOpenMap f) {U : Set X}
    (h : IsOpen U) (t : Set.InjOn f U) (c : Contraction U) : Patch (f '' U) := by
  let : Nonempty X := ⟨c.center⟩
  let g := Function.invFunOn f U
  refine Patch.one (o _ h) ⟨f c.center,Set.mem_image_of_mem _ c.mem,
    fun p => f (c.f (p.1,g p.2)),?_,?_,?_,?_⟩
  · apply f.continuous.comp_continuousOn
    apply c.cont.comp
    · exact continuousOn_fst.prodMk ((inverse_open f o h t).comp continuousOn_snd (fun _ q => q.2))
    exact fun _ q => ⟨trivial,Function.invFunOn_mem q.2⟩
  · intro s x e
    exact Set.mem_image_of_mem _ (c.into s _ (Function.invFunOn_mem e))
  · intro x e
    rw [c.start _ (Function.invFunOn_mem e)]
    exact Function.invFunOn_eq e
  intro x e
  rw [c.stop _ (Function.invFunOn_mem e)]

def tileD (h : Order N r) (D : Set Pt) := πL h '' sliceD N D

lemma tile_open {D : Set Pt} (h : Order N r) (g : OpenSector D) : IsOpen (tileD h D) :=
  (cover h).isOpenMap _ (g.isOpen.preimage continuous_subtype_val)

lemma tile_patch {D : Set Pt} (h : Order N r) (g : OpenSector D)
    (u : Set.InjOn (πL h) (sliceD N D)) : Patch (tileD h D) := by
  by_cases v : (sliceD N D).Nonempty
  · obtain ⟨z,t⟩ := v
    exact patch_image _ (cover h).isOpenMap (g.isOpen.preimage continuous_subtype_val)
      u (g.contract t).some
  rw [tileD,Set.not_nonempty_iff_eq_empty.mp v,Set.image_empty]
  exact Patch.empty

end CyclicBar.Geo
