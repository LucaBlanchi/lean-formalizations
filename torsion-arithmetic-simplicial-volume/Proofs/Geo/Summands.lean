module

public import Proofs.Geo.Digits

/-! What remains visible from the integral cohomology after multiplication by a prime power. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

abbrev Parts (p B : ℕ) {r : ℕ} (t : Fin r → ℕ) :=
  (Fin B → ℤ) × ((i : Fin r) → Mod p (t i))

def Records (p : ℕ) (X : SSet.{u}) (d B : ℕ) {r : ℕ} (t : Fin r → ℕ) :=
  ∃ (i : Parts p B t →ₗ[ℤ] Cohomology ℤ X d) (j : Cohomology ℤ X d →ₗ[ℤ] Parts p B t),
    Function.LeftInverse j i

abbrev LeftRoom (p h l B : ℕ) {r : ℕ} (t : Fin r → ℕ) :=
  (Fin B → Fin (p^l)) × ((i : Fin r) → Room p (t i) h l)

abbrev RightRoom (p h l : ℕ) {r : ℕ} (t : Fin r → ℕ) :=
  (i : Fin r) → Room p (t i) h l

variable {B C r s : ℕ} {t : Fin r → ℕ} {z : Fin s → ℕ}

lemma Records.left (g : Records p X d B t) (h l : ℕ) :
    ∃ x : LeftRoom p h l B t → Cohomology ℤ X d, ∀ i j w,
      (p:ℤ)^h • (x i - x j) = (p:ℤ)^(h+l) • w → i = j := by
  obtain ⟨f,u,a⟩ := g
  let x (i : LeftRoom p h l B t) : Parts p B t :=
    (fun b => (i.1 b).val,fun b => (i.2 b).val)
  refine ⟨fun i => f (x i),?_⟩
  intro i j w e
  have v := congrArg u e
  simp only [map_smul,map_sub,a _] at v
  apply Prod.ext
  · funext b
    have q := congrArg (fun y : Parts p B t => y.1 b) v
    exact visible (i.1 b) (j.1 b) (h:=h) (t:=h+l) ⟨(u w).1 b,q⟩ le_rfl
  funext b
  exact left_digit _ _ ((u w).2 b) (congrArg (fun y : Parts p B t => y.2 b) v)

lemma Records.right (g : Records p X d B t) (h l : ℕ) :
    ∃ y : RightRoom p h l t → Cohomology ℤ X d, Function.Injective (fun i => (p:ℤ)^h • y i) ∧
      ∀ i, (p:ℤ)^(h+l) • y i = 0 := by
  obtain ⟨f,u,a⟩ := g
  let y (i : RightRoom p h l t) : Parts p B t := (0,fun j => rightDigit _ _ _ _ (i j))
  refine ⟨fun i => f (y i),?_,?_⟩
  · intro i j e
    have v := congrArg u e
    simp only [map_smul,a _] at v
    funext b
    exact right_digit _ _ (congrArg (fun x : Parts p B t => x.2 b) v)
  intro i
  rw [←map_smul]
  refine Eq.trans (congrArg f ?_) (map_zero f)
  apply Prod.ext
  · exact smul_zero (M:=Fin B → ℤ) ((p:ℤ)^(h+l))
  exact funext fun j => right_killed (i j)

def visibleCount (l h B : ℕ) (t : Fin r → ℕ) (z : Fin s → ℕ) :=
  l*B + (∑ i, min l (t i-h)) + (∑ i, min l (z i-h))

lemma separated_digits (g : Records p X d B t) (j : Records p X (d+1) C z) (h l : ℕ) :
    Separated p h (h+l) X d (Fin (p^(visibleCount l h B t z))) := by
  obtain ⟨x,u⟩ := g.left h l
  obtain ⟨y,v,w⟩ := j.right h l
  apply (combine_tests x y u v w).reindex
  apply Equiv.toEmbedding
  apply Fintype.equivOfCardEq
  simp [visibleCount,LeftRoom,RightRoom,Room,Fintype.card_pi,pow_add,pow_mul,prod_pow_eq_pow_sum]

end Profile

end CapVolume
