module

public import Proofs.Geo.Sweep

/-! Upper cost certificates as lists of simplices with coefficient one. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

def Cheap (c : Sc A X n) (b : ℕ) :=
  ∃ f : Fin b → Sc A X n, (∀ i, f i = 0 ∨ ∃ x, f i = cell x) ∧ c = ∑ i, f i

lemma Cheap.seed (X : Type) [TopologicalSpace X] : Cheap (Geo.seed (A:=A) X) 1 :=
  ⟨fun _ => Geo.seed X,fun _ => Or.inr ⟨_,rfl⟩,by simp⟩

lemma Cheap.map {d : Sc A X n} {b : ℕ} (p : Cheap d b) (F : Sc A X n →ₗ[A] Sc A Y m)
    (w : ∀ x, F (cell x) = 0 ∨ ∃ y, F (cell x) = cell y) : Cheap (F d) b := by
  obtain ⟨f,t,rfl⟩ := p
  refine ⟨F ∘ f,fun i => ?_,by rw [map_sum];rfl⟩
  rcases t i with e|⟨x,e⟩
  · exact Or.inl (by simp [e])
  rw [Function.comp_apply,e]
  exact w x

lemma Cheap.push {d : Sc A X n} {b : ℕ} (p : Cheap d b) (f : C(X,Y)) :
    Cheap (Geo.push f d) b :=
  p.map _ (fun _ => Or.inr ⟨_,push_cell _ _⟩)

lemma Cheap.cone {d : Sc A X n} {b : ℕ} (p : Cheap d b) (H : Contraction U) :
    Cheap (H.cone d) b := by
  refine p.map _ fun x => ?_
  by_cases t : Within U x
  · exact Or.inr ⟨_,H.cone_cell _ t⟩
  left
  rw [Contraction.cone,applyCell_cell,dite_eq_right t]

lemma Cheap.total {b : ℕ} (p : Cheap c b) (h : Allowed N r) : Cheap (Geo.total h c) (b*(2*r)) := by
  obtain ⟨f,t,rfl⟩ := p
  let e : Fin (b*(2*r)) ≃ Fin b × ZMod (2*r) :=
    Fintype.equivOfCardEq (by simp [ZMod.card])
  refine ⟨fun i => shift h (e i).2 (f (e i).1),?_,?_⟩
  · intro i
    dsimp only
    rcases t (e i).1 with w|⟨x,w⟩
    · exact Or.inl (by rw [w,map_zero])
    right
    rw [w]
    exact ⟨_,push_cell _ _⟩
  rw [map_sum]
  simp only [total_eq]
  rw [←Fintype.sum_prod_type (fun i : Fin b × ZMod (2*r) => shift h i.2 (f i.1))]
  exact (Fintype.sum_equiv e _ _ (by intros;rfl)).symm

end CyclicBar.Geo
