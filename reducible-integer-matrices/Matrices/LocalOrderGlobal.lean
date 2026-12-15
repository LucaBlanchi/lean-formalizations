module

public import Matrices.LocalOrderProduct
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Simultaneous count of saturated lattices by their primary decompositions. -/
namespace Matrices.LocalOrder.PowerOrder
noncomputable section
open Module Finset
variable {a k n : ℕ} {O : Type} [CommRing O] (P : PowerOrder O k)

def IsGlobal (H : Submodule ℤ (Fin a → O)) : Prop :=
  (∀ x ∈ H,P.θ • x ∈ H) ∧ Submodule.span O (H : Set (Fin a → O)) = ⊤

def globalSet (a : ℕ) := {H : Submodule ℤ (Fin a → O) | P.IsGlobal H}

def globalCount (a : ℕ) := (P.globalSet a).ncard

theorem global_conductor {H : Submodule ℤ (Fin a → O)} (h : P.IsGlobal H) (x : Fin a → O) :
    P.R.toAddSubgroup.index • x ∈ H := by
  have hh : x ∈ Submodule.span O (H : Set (Fin a → O)) := h.2.symm ▸ Submodule.mem_top
  suffices ∀ z : O,(P.R.toAddSubgroup.index • z) • x ∈ H by
    simpa only [smul_assoc,one_smul] using this 1
  induction hh using Submodule.span_induction with
  | mem y hy =>
    exact fun z => P.smul_mem H h.1 hy ⟨_,P.R.toAddSubgroup.nsmul_index_mem z⟩
  | zero => intro z; simp
  | add y z _ _ hy hz => intro t; rw [smul_add]; exact H.add_mem (hy t) (hz t)
  | smul r y _ hy =>
    intro t;rw [← mul_smul,smul_mul_assoc];exact hy _

def globalPart (p : ℕ) (H : Submodule ℤ (Fin a → O)) :=
  H.comap ((ordCompl[p] P.R.toAddSubgroup.index) • LinearMap.id)

theorem part_contains (p : ℕ) (H : Submodule ℤ (Fin a → O)) : H ≤ P.globalPart p H :=
  fun _ hx => H.toAddSubgroup.nsmul_mem hx _

theorem globalPart_local [IsAddTorsionFree O] [Module.Free ℤ O] [Module.Finite ℤ O]
    {p : ℕ} (hp : p.Prime) {H : Submodule ℤ (Fin a → O)} (h : P.IsGlobal H) :
    P.IsLocal p (P.globalPart p H) := by
  let m := P.R.toAddSubgroup.index
  refine ⟨?_,?_,top_unique (h.2 ▸ Submodule.span_mono
    (show (H : Set (Fin a → O)) ⊆ _ from P.part_contains p H))⟩
  · have he : (nsmulAddMonoidHom (α := Fin a → O) (ordProj[p] m)).range ≤
        (P.globalPart p H).toAddSubgroup := by
      rintro _ ⟨x,rfl⟩
      change (ordCompl[p] m) • ((ordProj[p] m) • x) ∈ H
      rw [← mul_smul,mul_comm,Nat.ordProj_mul_ordCompl_eq_self]
      exact P.global_conductor h x
    have hi := AddSubgroup.index_dvd_of_le he
    rw [AddSubgroup.index_range_nsmul,← pow_mul] at hi
    obtain ⟨i,_,h⟩ := (Nat.dvd_prime_pow hp).mp hi
    exact ⟨i,h⟩
  · intro x hx
    change (ordCompl[p] m) • (P.θ • x) ∈ H
    rw [smul_comm]
    exact h.1 _ hx

theorem parts_le {H J : Submodule ℤ (Fin a → O)} (hj : P.IsGlobal J)
    (he : ∀ p ∈ P.R.toAddSubgroup.index.primeFactors, P.globalPart p H ≤ P.globalPart p J) :
    H ≤ J := by
  intro x hx
  let m := P.R.toAddSubgroup.index
  let d := addOrderOf (J.mkQ x)
  have hd (l : ℕ) (hl : l • x ∈ J) : d ∣ l := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero J).mpr hl
  have hdm := hd m (P.global_conductor hj x)
  have h1 : d = 1 := by
    by_contra hn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    have hpm := Nat.mem_primeFactors.mpr ⟨hp,hpd.trans hdm,P.full⟩
    exact Nat.not_dvd_ordCompl hp P.full (hpd.trans
      (hd (ordCompl[p] m) (he p hpm (P.part_contains p H hx))))
  exact (Submodule.Quotient.mk_eq_zero J).mp (AddMonoid.addOrderOf_eq_one_iff.mp h1)

theorem global_bound [IsAddTorsionFree O] [Module.Free ℤ O] [Module.Finite ℤ O]
    (hn : a*(k+1) ≤ n) :
    let m := P.R.toAddSubgroup.index
    (P.globalSet a).Finite ∧ P.globalCount a ≤ m^(a^2) * m.divisors.card^localExponent n := by
  classical
  intro m
  let S (p : m.primeFactors) := {H : Submodule ℤ (Fin a → O) | P.IsLocal p H}
  let (p : m.primeFactors) : Fintype (S p) :=
    (P.local_bound hn (Nat.prime_of_mem_primeFactors p.property)).1.fintype
  let f : P.globalSet a → ∀ p : m.primeFactors,S p := fun H p =>
    ⟨_,P.globalPart_local (Nat.prime_of_mem_primeFactors p.property) H.property⟩
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have hh (p) (hp : p ∈ m.primeFactors) : P.globalPart p x.val = P.globalPart p y.val :=
      congrArg Subtype.val (congrFun he ⟨p,hp⟩)
    exact le_antisymm (P.parts_le y.property (fun p hp => (hh p hp).le))
      (P.parts_le x.property (fun p hp => (hh p hp).ge))
  let : Fintype (P.globalSet a) := Fintype.ofInjective f hi
  refine ⟨Set.toFinite _,le_trans ?_ (P.product_bound hn)⟩
  rw [globalCount,← Set.fintypeCard_eq_ncard]
  refine (Fintype.card_le_of_injective f hi).trans_eq ?_
  rw [Fintype.card_pi,← Finset.prod_attach m.primeFactors (P.localCount a)]
  change (∏ x ∈ m.primeFactors.attach,Fintype.card (S x)) = _
  exact Finset.prod_congr rfl fun p _ => Set.fintypeCard_eq_ncard (s:=S p)

end
end Matrices.LocalOrder.PowerOrder
