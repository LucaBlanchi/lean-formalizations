module

public import Proofs.PencilSimple
public import Proofs.Components
public import Proofs.Irr

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

namespace Pencil
open SemidirectProduct
variable (A : Pencil p K D)

open Finset Polynomial
variable [Finite K] [Finite Q] (R : Subgroup Q) (t : R →* D) (U : Act Q)

abbrev ind (a : K) := Act.coinduce R ((A.action a).restrict t)
abbrev plus (a : K) := Act.product (A.ind R t a) U.regular

lemma bound_card {I J : Type} [Finite I] [Finite J] (f : I → J)
    (k : ℕ) (h : ∀ j, Nat.card {i // f i = j} ≤ k) : Nat.card I ≤ Nat.card J * k := by
  let _ := Fintype.ofFinite J
  rw [card_sum f]
  refine (sum_le_sum (s := univ) fun j _ => h j).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]


variable (a : Irr p n → Degree p n K)

lemma twist_bound (ht : Function.Surjective t) (h : finrank (ZMod p) K = n) (ha : Select a)
    {I : Type} (x : I → Irr p n) (hi : Function.Injective x)
    (B : Act Q) (hb : Nat.card B = Nat.card A.V ^ R.index)
    (he : ∀ i, (A.ind R t (a (x i)).val).Equivalent B) : Nat.card I ≤ R.index := by
  have : Nontrivial A.V := A.inj.nontrivial
  obtain ⟨J,_,L,hc,hl⟩ := Act.component_list R Finite.one_lt_card B hb
  choose f hf using fun i => hl _ rfl (A.simple ((a (x i)).property.trans h.symm) t ht) (he i)
  apply le_trans _ hc
  apply Nat.card_le_card_of_injective f
  intro i j e
  have eq := hf i
  rw [e] at eq
  apply hi
  apply Subtype.ext
  rw [← ha,← ha]
  exact A.minpoly_eq ht (eq.trans (hf j).symm)

def iso : Setoid (Irr p n) where
  r x y := Nonempty ((A.plus R t U (a x).val).Split ≃* (A.plus R t U (a y).val).Split)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

lemma iso_bound (ht : Function.Surjective t) (h : finrank (ZMod p) K = n) (ha : Select a)
    (hu : Nat.card Q < Nat.card U) (y : Quotient (A.iso R t U a)) :
    Nat.card {x // Quotient.mk (A.iso R t U a) x = y} ≤ Nat.card (MulAut Q) * R.index := by
  have : Finite (Irr p n) := Finite.of_injective _ (select_inj ha)
  let I := {x // Quotient.mk (A.iso R t U a) x = y}
  let V := A.ind R t (a y.out).val
  have twist (x : I) : ∃ π : MulAut Q, (A.ind R t (a x.val).val).Equivalent
      (V.restrict π.toMonoidHom) := by
    obtain ⟨e⟩ : Nonempty ((A.plus R t U (a x.val).val).Split ≃* (A.plus R t U (a y.out).val).Split) :=
      Quotient.exact (x.property.trans y.out_eq.symm)
    exact Act.split_twist _ _ U hu e
  choose f hf using twist
  refine bound_card f _ fun π => ?_
  apply A.twist_bound R t a ht h ha (fun x => x.val.val)
    (fun _ _ h' => Subtype.ext (Subtype.ext h')) (V.restrict π.toMonoidHom)
  · exact Act.Orbit.coCard _ _
  · rintro ⟨x,rfl⟩
    exact hf x

lemma many (ht : Function.Surjective t) (h : finrank (ZMod p) K = n)
    (hu : Nat.card Q < Nat.card U) (ha : Select a) :
    ∃ (I : Type) (_ : Finite I) (x : I → Irr p n),
      Nat.card (Irr p n) ≤ Nat.card I * (Nat.card (MulAut Q) * R.index) ∧
      ∀ i j, i ≠ j → IsEmpty ((A.plus R t U (a (x i)).val).Split ≃* (A.plus R t U (a (x j)).val).Split) := by
  have : Finite (Irr p n) := Finite.of_injective _ (select_inj ha)
  refine ⟨Quotient (A.iso R t U a),inferInstance,Quotient.out,?_,fun i j ne =>
    ⟨fun e => ne (i.out_eq.symm.trans ((Quotient.sound (s := A.iso R t U a) ⟨e⟩).trans j.out_eq))⟩⟩
  exact bound_card (Quotient.mk _) _ (A.iso_bound R t U a ht h ha hu)

end Pencil
end TwoProfiles.Families
