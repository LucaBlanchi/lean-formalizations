module

public import Proofs.Chain
public import Mathlib.Algebra.Field.ZMod
public import Proofs.Trace
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act

variable {Q : Type} [Group Q] [Finite Q] {A : Act Q} {p m : ℕ}

theorem Indec.cyclic_bound [Fact p.Prime] [IsCyclic Q] (hq : IsPGroup p Q)
    (hi : A.Indec) (hk : A.Killed p) : Nat.card A ≤ p ^ Nat.card Q := by
  let _ := AddCommGroup.zmodModule (G := Additive A) (n := p) (fun x => hk x.toMul)
  have : Nontrivial (Additive A) := hi.1
  let E := Module.End (ZMod p) (Additive A)
  let t : Q →* E := RingAction.rep A
  obtain ⟨q,hq'⟩ := IsCyclic.exists_monoid_generator (α := Q)
  let D := t q - 1
  have hd : D ^ Nat.card Q = 0 := by
    have hc : CharP E p := charP_of_injective_algebraMap' (ZMod p) p
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hq
    unfold D
    rw [hn,sub_pow_char_pow_of_commute p n (Commute.one_right _),one_pow,
      ← map_pow,← hn,pow_card_eq_one',map_one,sub_self]
  have h (f : Module.End (ZMod p) (Additive A)) (hf : ∀ x, f (D x) = D (f x))
      (hw : ∃ x, x ≠ 0 ∧ f x = x) : Function.Injective f := by
    have comm (x) : f (t q x) = t q (f x) := by
      have e : f (t q x - x) = t q (f x) - f x := hf x
      rw [map_sub] at e
      simpa only [sub_add_cancel] using congrArg (· + f x) e
    let g : A →* A := MonoidHom.toAdditive.symm f.toAddMonoidHom
    have hg : A.Respects A g := by
      intro r x
      obtain ⟨n,rfl⟩ := hq' r
      change f (t (q^n) (Additive.ofMul x)) = t (q^n) (f (Additive.ofMul x))
      rw [map_pow]
      induction n with
      | zero => rw [pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,comm,ih]
    obtain ⟨x,hx,he⟩ := hw
    by_contra hn
    exact hx (hi.fixed hg hn (x := x.toMul) he)
  have b := Chain.bound (K := ZMod p) (V := Additive A) D (Nat.card Q) hd h
  rw [Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at b
  exact b

set_option maxHeartbeats 600000 in
theorem bounded_of_sylow (hm : m ≠ 0) (h : SylowCondition Q m) : Bounded Q m := by
  refine ⟨(m ^ Nat.card Q) ^ Nat.card Q,fun A hk hi => ?_⟩
  obtain ⟨p,hp,hd,hg⟩ := hi.primary hk
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let P : Sylow p Q := Classical.arbitrary _
  have hc : p.Coprime P.toSubgroup.index := hp.coprime_iff_not_dvd.mpr P.not_dvd_index
  by_cases h2 : p^2 ∣ m
  · have := (h p hd P).1 h2
    refine hi.transfer P.toSubgroup (b := m ^ Nat.card Q) hk hg hc ?_
    intro U hu hU
    exact (hU.trivial_bound hu hm).trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm)
        (show 1 ≤ Nat.card Q from Nat.card_pos))
  have := (h p hd P).2 h2
  have hs : Nat.card P ≤ Nat.card Q := Nat.card_le_card_of_injective
    P.toSubgroup.subtype Subtype.val_injective
  refine hi.transfer P.toSubgroup (b := m ^ Nat.card Q) (elementary hp hg hk h2) hg hc ?_
  intro U hu hU
  exact (hU.cyclic_bound P.isPGroup' hu).trans ((Nat.pow_le_pow_right hp.pos hs).trans
    (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) _))

end TwoProfiles.Tests.Act
