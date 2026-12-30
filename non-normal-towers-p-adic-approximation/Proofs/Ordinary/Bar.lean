module
public import Proofs.Ordinary.Translate

@[expose] public noncomputable section
attribute [local instance] NonNormalTower.ringIdSurj
namespace NonNormalTower.Ordinary
open Function Finset Filter
open scoped Classical

open Monoid Mapping
variable {p : ℕ} {R : Type} [CommRing R]

/-- Inhomogeneous, unnormalized cocycles for the trivial action. -/
def cycles (B R : Type) [Group B] [CommRing R] : Submodule R (B → B → R) where
  carrier := {c | ∀ g h k, c h k - c (g*h) k + c g (h*k) - c g h = 0}
  zero_mem' := by intro g h k; simp
  add_mem' := by
    intro a b ha hb g h k
    simp only [Pi.add_apply]
    linear_combination ha g h k + hb g h k
  smul_mem' := by
    intro r a ha g h k
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,← mul_add,ha g h k,mul_zero]

def cob (B R : Type) [Group B] [CommRing R] : (B → R) →ₗ[R] cycles B R where
  toFun f := ⟨fun g h => f h - f (g*h) + f g,by
    intro g h k
    simp only [mul_assoc]
    ring⟩
  map_add' f g := by
    apply Subtype.ext; funext a b
    change (f b+g b) - (f (a*b)+g (a*b)) + (f a+g a) =
      (f b - f (a*b) + f a) + (g b - g (a*b) + g a)
    ring
  map_smul' r f := by
    apply Subtype.ext; funext a b
    change (r*f b) - r*f (a*b) + r*f a = r*(f b-f (a*b)+f a)
    ring

abbrev H2 (B R : Type) [Group B] [CommRing R] := (cycles B R) ⧸ LinearMap.range (cob B R)

variable (K : Subgroup (GroupAt p))

abbrev Down (R : Type) := Roles p → GroupAt p ⧸ K → R
abbrev Cells2 (R : Type) [CommRing R] :=
  ∀ i : Roles p, cellCoeff R (A := magnitude p i) (actionAt K i)

def pull (f : Down K R) : Faces p R := fun i z => f i ↑z

def q : Down K R →ₗ[R] Cells2 K R where
  toFun f i := Submodule.Quotient.mk (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma surj_q : Surjective (q (R:=R) K) := by
  intro t
  choose f hf using fun i => Submodule.Quotient.mk_surjective _ (t i)
  exact ⟨f,funext hf⟩

omit [CommRing R] in
lemma pulled (f : Faces p R) (h : ∀ (g : K) i z, f i (z*g) = f i z) :
    ∃ t : Down K R, pull K t = f := by
  refine ⟨fun i a => f i a.out,?_⟩
  funext i z
  exact ((h (tail K z) i (front K z)).symm.trans (congrArg (f i) (decomp K z)))

lemma edge_exact (e : Edges p R) (h : ∀ g : K, right g e = e) (t : Down K R)
    (ht : bd e = pull K t) : q K t = 0 := by
  funext i
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(fun a => (e i).1 a.out,fun a => (e i).2 a.out),?_⟩
  have ha (z : GroupAt p) : (e i).1 (front K z) = (e i).1 z := by
    have := congrFun (congrArg Prod.fst (congrFun (h (tail K z)) i)) (front K z)
    change (e i).1 (front K z*_) = _ at this
    rwa [decomp,eq_comm] at this
  have hb (z : GroupAt p) : (e i).2 (front K z) = (e i).2 z := by
    have := congrFun (congrArg Prod.snd (congrFun (h (tail K z)) i)) (front K z)
    change (e i).2 (front K z*_) = _ at this
    rwa [decomp,eq_comm] at this
  funext a
  obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective a
  let α := universalSheet p i
  let x := x (magnitude p i)
  let y := (Mapping.t (magnitude p i))⁻¹
  change (e i).1 (front K (α y z)) + (e i).2 (front K (α (x*y) z)) -
    (e i).2 (front K (α y z)) -
    ∑ j ∈ range (magnitude p i), (e i).1 (front K (α (x^j) z)) = _
  simp only [ha,hb]
  exact congrFun (congrFun ht i) z

end NonNormalTower.Ordinary
