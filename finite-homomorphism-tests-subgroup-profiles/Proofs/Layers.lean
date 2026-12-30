module

public import Proofs.Characters
public import Proofs.Jordan

@[expose] public noncomputable section

namespace TwoProfiles.Tests

structure Layers (p n : ℕ) where
  M : Type
  [add : AddCommGroup M]
  [fin : Finite M]
  top : M →+ Vec p n
  soc : Vec p n →+ M
  onto : Function.Surjective top
  inj : Function.Injective soc
  exactness : ∀ x, top x = 0 ↔ ∃ z, soc z = x
attribute [instance] Layers.add Layers.fin

namespace Layers
variable {P : Type} [Group P] {p n : ℕ} [Fact p.Prime] (A : Layers p n)

lemma ts (x : Vec p n) : A.top (A.soc x) = 0 := (A.exactness _).mpr ⟨x,rfl⟩

lemma idempotent (f : A.M →+ A.M) (hf : ∀ x, f (f x) = f x)
    (h1 : ∀ x, f (A.soc (A.top x)) = A.soc (A.top (f x)))
    (h2 : ∀ x, f (A.soc (Vec.shift (A.top x))) = A.soc (Vec.shift (A.top (f x)))) :
    (∀ x, f x = 0) ∨ ∀ x, f x = x := by
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp A.onto
  let g (x) := A.top (f (s x))
  have sg (x) : A.soc (g x) = f (A.soc x) := by
    unfold g
    rw [← h1,hs _]
  let r : Vec p n →+ Vec p n := {
    toFun := g
    map_zero' := by apply A.inj; rw [sg,map_zero,map_zero]
    map_add' x y := by apply A.inj; rw [sg,map_add,map_add,map_add,sg,sg] }
  have sr (x) : A.soc (r x) = f (A.soc x) := sg x
  have tr (x) : r (A.top x) = A.top (f x) := A.inj (by rw [sr,h1])
  have hr (x) : r (r x) = r x := A.inj (by rw [sr,sr,hf])
  have hj (x) : r (Vec.shift x) = Vec.shift (r x) := by
    obtain ⟨y,rfl⟩ := A.onto x
    apply A.inj
    rw [sr,h2,tr]
  rcases Vec.local_idempotent r hr hj with hz|ho
  · left
    intro x
    obtain ⟨y,hy⟩ := (A.exactness (f x)).mp (by rw [← tr,hz])
    rw [← hf x,← hy,← sr,hz,map_zero]
  · right
    intro x
    obtain ⟨y,hy⟩ := (A.exactness (f x-x)).mp (by erw [map_sub,← tr,ho,sub_self])
    have e : f (f x-x) = f x-x := by rw [← hy,← sr,ho]
    exact sub_eq_zero.mp (e.symm.trans (by rw [map_sub,hf,sub_self]))

variable (a b : Character P p)

def shear (q : P) (x : A.M) :=
  x + A.soc (a.val q • A.top x + b.val q • Vec.shift (A.top x))

def act : Act P :=
  Act.create (Multiplicative A.M)
    (fun q x => Multiplicative.ofAdd (A.shear a b q x.toAdd))
    (fun x => by
      change A.shear a b 1 x.toAdd = x.toAdd
      simp [shear,a.one,b.one])
    (fun q r x => by
      change A.shear a b (q*r) x.toAdd = A.shear a b q (A.shear a b r x.toAdd)
      unfold shear
      rw [map_add A.top,ts,add_zero,a.mul,b.mul,add_smul,add_smul]
      simp only [map_add]
      ac_rfl)
    (fun q x y => by
      change A.shear a b q (x.toAdd+y.toAdd) = A.shear a b q x.toAdd + A.shear a b q y.toAdd
      simp only [shear,map_add,smul_add]
      ac_rfl)

theorem indec (h1 : (∃ q, a.val q = 1 ∧ b.val q = 0) ∨
      ∀ x : A.M, p • x = A.soc (A.top x))
    (h2 : ∃ q, a.val q = 0 ∧ b.val q = 1) :
    (A.act a b).Indec := by
  have ht : Nontrivial (Vec p n) := inferInstance
  refine ⟨A.inj.nontrivial,fun f hf hp => ?_⟩
  let g : A.M →+ A.M := AddMonoidHom.toMultiplicative.symm f
  have he (q : P) (x) :
      g (A.soc (a.val q • A.top x + b.val q • Vec.shift (A.top x))) =
        A.soc (a.val q • A.top (g x) + b.val q • Vec.shift (A.top (g x))) := by
    have e : g (A.shear a b q x) = A.shear a b q (g x) := hf q x
    unfold shear at e
    rw [map_add] at e
    exact add_left_cancel e
  apply A.idempotent g hp
  · intro x
    rcases h1 with ⟨q,hq,hr⟩|h
    · simpa only [hq,hr,one_smul,zero_smul,add_zero] using he q x
    · rw [← h,← h,map_nsmul]
  · intro x
    obtain ⟨q,hq,hr⟩ := h2
    simpa only [hq,hr,one_smul,zero_smul,zero_add] using he q x

lemma large : n < Nat.card (A.act a b) := by
  have h : Nat.card (Vec p n) ≤ Nat.card (A.act a b) :=
    Nat.card_le_card_of_injective A.soc A.inj
  rw [Vec,Nat.card_fun,Nat.card_zmod,Nat.card_fin] at h
  exact (Nat.lt_two_pow_self (n := n)).trans_le ((Nat.pow_le_pow_left
    (Fact.out (p := Nat.Prime p)).two_le n).trans
      ((Nat.pow_le_pow_right (Fact.out (p := Nat.Prime p)).pos (Nat.le_succ n)).trans h))

end Layers
end TwoProfiles.Tests
