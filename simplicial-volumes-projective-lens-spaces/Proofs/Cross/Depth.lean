module

public import Proofs.Cross.Tile

/-! Intersections split into finitely many disjoint convex lifts. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma patch_union [Fintype ι] (f : ι → Set X) (p : ∀ i, Patch (f i))
    (e : ∀ i j x, x ∈ f i → x ∈ f j → i = j) : Patch (⋃ i, f i) := by
  suffices ∀ s : Finset ι, Patch (⋃ i ∈ s, f i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Patch.empty]
  | insert i s g ih =>
    rw [Finset.set_biUnion_insert]
    refine (p i).join ih (Set.disjoint_left.mpr ?_)
    intro x h v
    obtain ⟨j,q⟩ := Set.mem_iUnion.mp v
    obtain ⟨l,u⟩ := Set.mem_iUnion.mp q
    exact g ((e i j x h u).symm ▸ l)

def turned (a : ZMod r) (D : Set Pt) := {x : Pt | phase (expand a) • x ∈ D}

omit [NeZero r] in
lemma turned_open {D : Set Pt} (g : OpenSector D) (a : ZMod r) : OpenSector (turned a D) where
  isOpen := g.isOpen.preimage (show Continuous (fun x : Pt => phase (expand a) • x) by fun_prop)
  away e := g.away (by simpa [turned] using e)
  smul t h x e := by
    change phase (expand a) • t • x ∈ D
    rw [smul_comm]
    exact g.smul _ h _ e
  add x e y f := by
    change phase (expand a) • (x+y) ∈ D
    rw [smul_add]
    exact g.add _ e _ f

lemma tile_depth (h : Order N r) (D : ι → Set Pt)
    (g : ∀ i, OpenSector (D i))
    (u : ∀ i, Set.InjOn (πL h) (sliceD N (D i))) (s : Finset ι) :
    Depth s.card {x | ∃ i ∈ s, x ∈ tileD h (D i)} := by
  have t (v : Finset ι) (E : Set Pt) (a : OpenSector E)
      (b : Set.InjOn (πL h) (sliceD N E)) :
      Patch {x | x ∈ tileD h E ∧ ∀ i ∈ v, x ∈ tileD h (D i)} := by
    induction v using Finset.induction_on generalizing E with
    | empty => simpa using tile_patch h a b
    | insert i v _ ih =>
      let S (w : ZMod r) := E ∩ turned w (D i)
      let f (w : ZMod r) := {x | x ∈ tileD h (S w) ∧ ∀ j ∈ v, x ∈ tileD h (D j)}
      have q (w : ZMod r) : Patch (f w) :=
        ih _ (a.inter (turned_open (g _) w)) (b.mono fun _ t => t.1)
      have e : {x | x ∈ tileD h E ∧ ∀ j ∈ insert i v, x ∈ tileD h (D j)} = ⋃ w, f w := by
        ext x
        simp only [Set.mem_ofPred,forall_mem_insert,Set.mem_iUnion,f]
        constructor
        · rintro ⟨⟨y,l,rfl⟩,⟨z,m,j⟩,d⟩
          obtain ⟨w,rfl⟩ := eq_fiber.mp j
          exact ⟨w,⟨y,⟨l,m⟩,rfl⟩,d⟩
        rintro ⟨w,⟨y,⟨l,m⟩,rfl⟩,d⟩
        exact ⟨⟨y,l,rfl⟩,⟨deck h w y,m,πL_deck _ _⟩,d⟩
      rw [e]
      refine patch_union _ q ?_
      rintro i₁ i₂ _ ⟨⟨x,⟨l,m⟩,rfl⟩,_⟩ ⟨⟨y,⟨j,k⟩,d⟩,_⟩
      have q := b j l d
      subst y
      have z : deck h i₁ x = deck h i₂ x := u i m k ((πL_deck _ _).trans (πL_deck _ _).symm)
      have y := congrArg (label h) z
      rw [label_deck,label_deck] at y
      exact add_right_cancel y
  suffices Depth s.card {x | x ∈ (Set.univ : Set (Lens h)) ∧ ∃ i ∈ s, x ∈ tileD h (D i)} by
    simpa using this
  apply depth_of_cover s (fun i => tileD h (D i))
  rintro v ⟨i,e⟩ _
  have j := t v _ (g i) (u i)
  convert j using 1
  ext x
  simp only [Set.mem_ofPred,Set.mem_univ,true_and]
  exact ⟨fun d => ⟨d i e,d⟩,And.right⟩

end CyclicBar.Geo
