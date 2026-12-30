module

public import Proofs.Cross.Restricted

/-! The product with a contractible patch reduces to its first factor. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

def overD (X : Type) [TopologicalSpace X] (V : Set Y) : Set (X × Y) := Prod.snd ⁻¹' V

def footX (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y,X) :=
  ⟨Prod.fst,continuous_fst⟩

def rowX (X : Type) [TopologicalSpace X] (y : Y) : C(X,X × Y) :=
  ⟨fun x => (x,y),by fun_prop⟩

variable {V₁ V₂ : Set Y}

def slideX (X : Type) [TopologicalSpace X] (g : Contraction V₁) :
    LocalMap ((Set.univ : Set I) ×ˢ overD X V₁) (overD X V₁) where
  f p := (p.2.1,g.f (p.1,p.2.2))
  cont := (continuous_fst.comp continuous_snd).continuousOn.prodMk
    (g.cont.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn)
      (fun _ q => ⟨trivial,q.2⟩))
  into _ q := g.into _ _ q.2

lemma fills_row (g : Contraction V₁) {z : Sc A (X × Y) n}
    (h : Inside (overD X V₁) z) (e : Cycle z)
    (t : Fills Set.univ (push (footX X Y) z)) : Fills (overD X V₁) z := by
  let f := rowX X g.center
  have q : Set.MapsTo f Set.univ (overD X V₁) := fun _ _ => g.mem
  have v := local_deform (slideX X g) (f.comp (footX X Y))
    (fun x m => Prod.ext rfl (g.start _ m)) (fun x m => Prod.ext rfl (g.stop _ m)) h e
  rw [push_comp] at v
  simpa using (t.push q).sub v

lemma contract_high (g : Contraction V₁) (q : High A (Set.univ : Set X) (n+1)) :
    High A (overD X V₁) (n+1) :=
  fun _ h e => fills_row g h e (q _ (inside_univ _) (e.push _))

lemma Patch.overHigh (g : Patch V₁) (q : High A (Set.univ : Set X) (n+2)) :
    High A (overD X V₁) (n+2) := by
  induction g with
  | empty => exact empty_high _ _ _
  | one _ h => exact contract_high h q
  | @join U V u v e a b =>
    refine cover_high (open_cover (u.isOpen.preimage continuous_snd)
      (v.isOpen.preimage continuous_snd)) a b ?_
    change High A (Prod.snd ⁻¹' (U ∩ V) : Set (X × Y)) _
    rw [Set.disjoint_iff_inter_eq_empty.mp e]
    exact empty_high _ _ _

end CyclicBar.Geo
