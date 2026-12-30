module

public import Proofs.PencilDirect
public import Proofs.ProdCounts

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

namespace Pencil
open SemidirectProduct
variable (A : Pencil p K D)

lemma center_field [Finite K] (h : (minpoly (ZMod p) a).natDegree = finrank (ZMod p) K)
    (S : K →+ K) (he : ∀ x, S (a*x) = a*S x) (x : K) : S x = x*S 1 := by
  let L : IntermediateField (ZMod p) K := {
    carrier := {u | ∀ y, S (u*y) = u*S y}
    zero_mem' := fun _ => by simp
    one_mem' := fun _ => by simp
    add_mem' := fun {u v} hu hv y => by rw [add_mul,map_add,hu y,hv y,add_mul]
    mul_mem' := fun {u v} hu hv y => by rw [mul_assoc,hu _,hv _,mul_assoc]
    inv_mem' := fun {u} hu y => by
      by_cases hn : u = 0
      · simp [hn]
      apply mul_left_cancel₀ hn
      rw [← hu _,mul_inv_cancel_left₀ hn,mul_inv_cancel_left₀ hn]
    algebraMap_mem' := fun c y => by rw [← Algebra.smul_def,ZMod.map_smul,Algebra.smul_def] }
  have le : IntermediateField.adjoin (ZMod p) {a} ≤ L :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr he)
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq _ _).mpr h] at le
  have hx : ∀ y, S (x*y) = x*S y := le (show x ∈ (⊤ : IntermediateField (ZMod p) K) from trivial)
  exact (congrArg S (mul_one x).symm).trans (hx 1)

lemma layers (t : P →* D) (ht : Function.Surjective t) (f : A.V →+ A.V)
    (hf : ∀ g x, f (A.shear a (t g) x) = A.shear b (t g) (f x)) :
    ∃ S : K →+ K, (∀ x, S (A.top x) = A.top (f x)) ∧
      (∀ x, A.soc (S x) = f (A.soc x)) ∧ (∀ x, S (a*x) = b*S x) := by
  have eq (g : D) (x) : f (A.soc (A.lin a g * A.top x)) =
      A.soc (A.lin b g * A.top (f x)) := by
    obtain ⟨q,rfl⟩ := ht g
    have e := hf q x
    rw [shear,shear,map_add] at e
    exact add_left_cancel e
  have key (x) : A.soc (A.top (f x)) = f (A.soc (A.top x)) := by
    rcases A.fixed with ⟨q,hq⟩|h
    · simpa only [hq,one_mul] using (eq q x).symm
    rw [← h,← h,map_nsmul]
  obtain ⟨u,hu⟩ := Function.surjective_iff_hasRightInverse.mp A.onto
  let g (x) := A.top (f (u x))
  have hs (x) : A.soc (g x) = f (A.soc x) := by rw [show g x = A.top (f (u x)) from rfl,key,hu]
  let S : K →+ K := {
    toFun := g
    map_zero' := A.inj (by rw [hs,map_zero,map_zero])
    map_add' x y := A.inj (by rw [hs,map_add,map_add,map_add,hs,hs]) }
  have he (x) : S (A.top x) = A.top (f x) := A.inj ((hs _).trans (key _).symm)
  refine ⟨S,he,hs,fun x => ?_⟩
  obtain ⟨q,hq⟩ := A.axis
  obtain ⟨x,rfl⟩ := A.onto x
  apply A.inj
  rw [he,show A.soc (S _) = _ from hs _,← hq a,eq,hq]

lemma simple [Finite K] (h : (minpoly (ZMod p) a).natDegree = finrank (ZMod p) K)
    (t : P →* D) (ht : Function.Surjective t) : ((A.action a).restrict t).Indec := by
  refine ⟨A.inj.nontrivial,fun f hf hp => ?_⟩
  let g : A.V →+ A.V := AddMonoidHom.toMultiplicative.symm f
  obtain ⟨S,he,hs,hS⟩ := A.layers (a := a) (b := a) t ht g (fun q x => hf q (Multiplicative.ofAdd x))
  have idg (x : A.V) : g (g x) = g x := hp (Multiplicative.ofAdd x)
  have heq : S 1 * S 1 = S 1 := (center_field h S hS (S 1)).symm.trans
    (A.inj (by rw [hs,hs,idg]))
  have heq' : S 1 ^ 2 = S 1 := by rw [sq,heq]
  rcases eq_zero_or_one_of_sq_eq_self heq' with hz|ho
  · left
    intro x
    let u : A.V := (show Multiplicative A.V from x).toAdd
    change g u = 0
    obtain ⟨v,hv⟩ := (A.exactness (g u)).mp (by rw [← he,center_field h S hS,hz,mul_zero])
    rw [← idg u,← hv,← hs,center_field h S hS,hz,mul_zero,map_zero]
  · right
    intro x
    let u : A.V := (show Multiplicative A.V from x).toAdd
    change g u = u
    obtain ⟨v,hv⟩ := (A.exactness (g u-u)).mp (by
      erw [map_sub,← he,center_field h S hS,ho,mul_one,sub_self])
    have e : g (g u-u) = g u-u := by rw [← hv,← hs,center_field h S hS,ho,mul_one]
    exact sub_eq_zero.mp (e.symm.trans (by rw [map_sub,idg,sub_self]))

lemma minpoly_eq [Finite K] {t : P →* D} (ht : Function.Surjective t)
    (e : ((A.action a).restrict t).Equivalent ((A.action b).restrict t)) :
    minpoly (ZMod p) a = minpoly (ZMod p) b := by
  obtain ⟨f,hf⟩ := e
  let g : A.V →+ A.V := AddMonoidHom.toMultiplicative.symm f.toMonoidHom
  obtain ⟨S,_,hs,hS⟩ := A.layers (a := a) (b := b) t ht g (fun q x => hf q (Multiplicative.ofAdd x))
  have hi : Function.Injective S := by
    intro x y he
    have h : g (A.soc x) = g (A.soc y) := by rw [← hs,← hs,he]
    exact A.inj (show A.soc x = A.soc y from
      f.injective (a₁ := Multiplicative.ofAdd (A.soc x)) (a₂ := Multiplicative.ofAdd (A.soc y)) h)
  exact (minpoly.eq_of_irreducible_of_monic
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ZMod p) b))
      (G.same_root S hi hS) (minpoly.monic (Algebra.IsIntegral.isIntegral _))).symm

end Pencil
end TwoProfiles.Families
