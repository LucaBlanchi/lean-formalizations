module

public import Proofs.WordModel

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
abbrev Words (n : ℕ) := List (Fin n × Bool)
def relations {n : ℕ} (r : List (Words n)) := FreeGroup.mk '' {x | x ∈ r}

def Printed (X : ℕ → Type) [∀ i, Group (X i)] :=
  ∃ (n : ℕ) (r : ℕ → List (Words n)), Primrec r ∧
    ∀ i, Nonempty (PresentedGroup (relations (r i)) ≃* X i)

open Subgroup QuotientGroup
variable {n : ℕ} {G : Type} [Group G] {π : FreeGroup (Fin n) →* G}

lemma map_list {X : Type} (l : List X) (f : X → ℕ → Words n)
    (h : ∀ x, Primrec (f x)) : Primrec (fun i => l.map (fun x => f x i)) := by
  induction l with
  | nil => exact Primrec.const []
  | cons x l ih => exact Primrec.list_cons.comp (h x) ih

lemma print_range {X : Type} [Finite X] (g : X → ℕ → G) (h : ∀ x, Spells π (g x)) :
    ∃ r : ℕ → List (Words n), Primrec r ∧
      ∀ i, π '' relations (r i) = Set.range (fun x => g x i) := by
  choose f hf he using h
  let _ := Fintype.ofFinite X
  let l := (Finset.univ : Finset X).toList
  refine ⟨_,map_list l f hf,fun i => ?_⟩
  ext y
  simp only [relations,Set.mem_image,Set.mem_ofPred_eq,List.mem_map,Set.mem_range]
  constructor
  · rintro ⟨_,⟨_,⟨x,_,rfl⟩,rfl⟩,rfl⟩
    exact ⟨x,(he x i).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,⟨_,⟨x,by simp [l],rfl⟩,rfl⟩,he x i⟩

lemma static_list (s : Set (FreeGroup (Fin n))) (hs : s.Finite) :
    ∃ r : List (Words n), relations r = s := by
  have hw (w : FreeGroup (Fin n)) : ∃ l, FreeGroup.mk l = w := by
    rcases w with ⟨l⟩
    exact ⟨l,rfl⟩
  choose f hf using hw
  refine ⟨hs.toFinset.toList.map f,?_⟩
  ext w
  simp only [relations,Set.mem_image,Set.mem_ofPred_eq,List.mem_map,Finset.mem_toList,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [hf]
  exact fun h => ⟨f w,⟨w,h,rfl⟩,hf w⟩

theorem lifts {X : Type} [Finite X] {H : ℕ → Type} [∀ i, Group (H i)]
    (hp : Function.Surjective π) (hn : π.ker.IsFinitelyNormallyGenerated)
    (p : ∀ i, G →* H i) (hs : ∀ i, Function.Surjective (p i))
    (g : X → ℕ → G) (hg : ∀ x, Spells π (g x))
    (he : ∀ i, normalClosure (Set.range fun x => g x i) = (p i).ker) : Printed H := by
  obtain ⟨s,h,hs'⟩ := hn
  obtain ⟨r,hr⟩ := static_list s h
  obtain ⟨l,hl,el⟩ := print_range g hg
  refine ⟨n,fun i => l i ++ r,Primrec.list_append.comp hl (.const _),fun i => ?_⟩
  have e : relations (l i ++ r) = relations (l i) ∪ s := by
    rw [← hr]
    unfold relations
    rw [← Set.image_union]
    congr 1
    ext x; simp
  have hk : normalClosure (relations (l i ++ r)) = ((p i).comp π).ker := by
    rw [e,normalClosure_union,hs',← MonoidHom.comap_ker,← he,← el,
      ← map_normalClosure _ _ hp,comap_map_eq]
  exact ⟨(quotientMulEquivOfEq hk).trans (quotientKerEquivOfSurjective _ ((hs i).comp hp))⟩

end ProfiniteFibres.Machine
