module

public import Proofs.RepType
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public noncomputable section

namespace TwoProfiles.Tests

def SylowCondition (Q : Type) [Group Q] (m : ℕ) :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ m → ∀ P : Sylow p Q,
    (p^2 ∣ m → Subsingleton P) ∧ (¬p^2 ∣ m → IsCyclic P)

namespace Act
variable {Q : Type} [Group Q] {A : Act Q} {m p : ℕ}

lemma Indec.primary (h : A.Indec) (hk : A.Killed m) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ m ∧ IsPGroup p A := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n := Nat.card A) (by
    intro he
    obtain ⟨x,y,hne⟩ := h.1.exists_pair_ne
    exact hne ((Nat.card_eq_one_iff_unique.mp he).1.elim x y))
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  refine ⟨p,hp,hx ▸ orderOf_dvd_of_pow_eq_one (hk x),?_⟩
  let f : A →* A := powMonoidHom p
  have hf : A.Respects A f := fun q x => (map_pow (A.ρ q) x p).symm
  have hn : ¬Function.Injective f := by
    intro hi
    have e : x = 1 := hi (by
      change x ^ p = f 1
      rw [← hx,pow_orderOf_eq_one,map_one])
    rw [e,orderOf_one] at hx
    exact hp.ne_one hx.symm
  obtain ⟨n,_,e⟩ := h.fitting hf hn
  have eq (k : ℕ) (a : A) : f^[k] a = a^(p^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih,pow_succ,pow_mul]; rfl
  exact isPGroup_iff_exists_pow_pow_eq_one.mpr ⟨n,fun a => (eq n a).symm.trans (e a)⟩

lemma elementary (hp : Nat.Prime p) (h : IsPGroup p A)
    (hk : A.Killed m) (h2 : ¬ p^2 ∣ m) : A.Killed p := by
  intro x
  apply orderOf_dvd_iff_pow_eq_one.mp
  obtain ⟨n,hn⟩ := isPGroup_iff_orderOf_dvd_pow.mp h x
  obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow hp).mp hn
  have kl : k ≤ 1 := by
    by_contra! hlt
    apply h2
    exact (pow_dvd_pow p hlt).trans (he ▸ orderOf_dvd_of_pow_eq_one (hk x))
  rw [he]
  simpa only [pow_one] using pow_dvd_pow p kl

def trivial (Q : Type) [Group Q] (M : Type) [CommGroup M] [Finite M] : Act Q :=
  { M := M, ρ := 1 }

theorem Indec.trivial_bound [Subsingleton Q] (h : A.Indec) (hk : A.Killed m) (hm : m ≠ 0) :
    Nat.card A ≤ m := by
  classical
  obtain ⟨I,_,n,hn,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let _ (i : I) : NeZero (n i) := ⟨by have := hn i; omega⟩
  let U (i : I) := trivial Q (Multiplicative (ZMod (n i)))
  let r : A ≃* pi U := e
  have hr : A.Respects (pi U) r := by
    intro q x
    rw [Subsingleton.elim q 1,one_apply,one_apply]
  obtain ⟨i,hi,_⟩ := h.retract U r.toMonoidHom r.symm.toMonoidHom hr hr.symm r.symm_apply_apply
  have hu : (U i).Killed m := by
    intro x
    let a := incl U i x
    have h1 := congrArg (fun y => proj U i (r y)) (hk (r.symm a))
    have h2 : proj U i a = x := Pi.mulSingle_eq_same (M := fun j => (U j).M) i x
    simpa only [map_pow,map_one,r.apply_symm_apply,h2] using h1
  apply hi.trans
  change Nat.card (Multiplicative (ZMod (n i))) ≤ m
  rw [← IsCyclic.exponent_eq_card]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hu)

end Act
end TwoProfiles.Tests
