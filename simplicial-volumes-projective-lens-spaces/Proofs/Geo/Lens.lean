module

public import Proofs.Geo.DeckTower
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-! Lens spaces as actual quotient spaces and lifting of arbitrary singular simplices. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

open Topology Filter

@[instance_reducible] def action (h : Order N r) : AddAction (ZMod r) (Sphere N) where
  vadd a x := deck h a x
  zero_vadd x := by change deck h 0 x = x;rw [deck_zero];rfl
  add_vadd a b x := by change deck h (a+b) x = deck h a (deck h b x);rw [deck_add];rfl

def orbit (_h : Order N r) : Setoid (Sphere N) :=
  Relation.EqvGen.setoid fun x y => ∃ a : ZMod r, phase (expand a) • y.val = x.val

abbrev Lens (h : Order N r) := Quotient (orbit h)

def πL (h : Order N r) : C(Sphere N,Lens h) :=
  ⟨Quotient.mk _,continuous_quot_mk⟩

lemma eq_fiber {x y : Sphere N} : πL h x = πL h y ↔ ∃ a : ZMod r, deck h a y = x :=
  by
    refine Quotient.eq.trans ?_
    constructor
    · intro p
      change Relation.EqvGen _ x y at p
      induction p with
      | rel x y e => exact ⟨e.choose,Subtype.ext e.choose_spec⟩
      | refl x => exact ⟨0,by rw [deck_zero];rfl⟩
      | symm x y _ ih =>
        obtain ⟨a,rfl⟩ := ih
        exact ⟨-a,by rw [←ContinuousMap.comp_apply,←deck_add,neg_add_cancel,deck_zero];rfl⟩
      | trans x y z _ _ p q =>
        obtain ⟨a,rfl⟩ := p
        obtain ⟨b,rfl⟩ := q
        exact ⟨a+b,by rw [deck_add];rfl⟩
    rintro ⟨a,rfl⟩
    exact Relation.EqvGen.rel _ _ ⟨a,rfl⟩

omit [NeZero r] in lemma πL_surj (h : Order N r) : Function.Surjective (πL h) := Quotient.mk_surjective

@[simp] lemma πL_deck (a : ZMod r) (x : Sphere N) :
    πL h (deck h a x) = πL h x := eq_fiber.mpr ⟨a,rfl⟩

lemma cover (h : Order N r) : IsCoveringMap (πL h) := by
  let := action h
  suffices IsAddQuotientCoveringMap (πL h) (ZMod r) from this.isCoveringMap
  refine { toIsQuotientMap := isQuotientMap_quotient_mk'
           continuous_const_vadd := fun a => (deck h a).continuous
           apply_eq_iff_mem_orbit := eq_fiber
           disjoint := ?_ }
  intro x
  have E (a : ZMod r) : ∃ U ∈ 𝓝 x, ∀ y ∈ U, deck h a y ∈ U → a = 0 := by
    by_cases v : a = 0
    · exact ⟨Set.univ,univ_mem,fun _ _ _ => v⟩
    obtain ⟨U,V,ho,go,hx,hy,d⟩ := t2_separation
      (show x ≠ deck h a x from fun e => v (deck_free h _ _ e.symm))
    exact ⟨U ∩ (deck h a ⁻¹' V),inter_mem (ho.mem_nhds hx)
      ((go.preimage (deck h a).continuous).mem_nhds hy),
      fun y yU g => (Set.disjoint_left.mp d g.1 yU.2).elim⟩
  choose U hu e using E
  refine ⟨⋂ a, U a, iInter_mem.mpr hu,?_⟩
  rintro a ⟨_,⟨y,hy,rfl⟩,q⟩
  exact e a y (Set.mem_iInter.mp hy a) (Set.mem_iInter.mp q a)

lemma lift_exists (x : Sing (Lens h) n) : ∃ y : Sing (Sphere N) n, post (πL h) y = x := by
  cases n with
  | zero => exact ⟨empty _,by rw [eq_empty (post _ _),eq_empty x]⟩
  | succ n =>
    have := contract n
    have := (body_space n).2.2
    let i : Body (n+1) := StdSimplex.single 0
    obtain ⟨v,e⟩ := πL_surj h (x i)
    obtain ⟨y,⟨_,t⟩,_⟩ := (cover h).existsUnique_continuousMap_lifts x i v e
    exact ⟨y,ContinuousMap.ext (congrFun t)⟩

lemma post_deck (a : ZMod r) (x : Sing (Sphere N) n) :
    post (πL h) (post (deck h a) x) = post (πL h) x :=
  ContinuousMap.ext fun _ => πL_deck a _

lemma lift_unique {x y : Sing (Sphere N) n} (e : post (πL h) x = post (πL h) y) :
    ∃ a : ZMod r, post (deck h a) y = x := by
  cases n with
  | zero => exact ⟨0,by rw [eq_empty (post _ _),eq_empty x]⟩
  | succ n =>
    have := contract n
    have := (body_space n).2.2
    let i : Body (n+1) := StdSimplex.single 0
    obtain ⟨a,g⟩ := eq_fiber.mp (show πL h (x i) = πL h (y i) from DFunLike.congr_fun e i)
    have t := (cover h).existsUnique_continuousMap_lifts (post (πL h) x) i (x i) rfl
    refine ⟨a,t.unique ⟨g,?_⟩ ⟨rfl,rfl⟩⟩
    exact congrArg DFunLike.coe ((post_deck a y).trans e.symm)

end CyclicBar.Geo
