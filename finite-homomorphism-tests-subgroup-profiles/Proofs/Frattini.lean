module

public import Proofs.Central

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

namespace G

lemma frattini_test (f : G C a →* Multiplicative (ZMod p)) {x : G C a}
    (hx : x ∈ frattini (G C a)) : f x = 1 := by
  let T := Multiplicative (ZMod p)
  have hc : Fact (Nat.card T).Prime :=
    ⟨by rw [show Nat.card T = p from Nat.card_zmod p]; exact Fact.out⟩
  have hb : IsCoatom (⊥ : Subgroup T) := by
    refine ⟨bot_ne_top,fun H h => ?_⟩
    exact H.eq_bot_or_eq_top_of_prime_card.resolve_left h.ne'
  by_contra hn
  have hs : f.range = ⊤ := f.range.eq_bot_or_eq_top_of_prime_card.resolve_left fun he =>
    hn (Subgroup.mem_bot.mp (show f x ∈ ⊥ from
      he ▸ (show f x ∈ f.range from ⟨_,rfl⟩)))
  have ht := frattini_le_comap_frattini_of_surjective (MonoidHom.range_eq_top.mp hs) hx
  exact hn (Subgroup.mem_bot.mp (frattini_le_coatom hb ht))

lemma frattini_eq (C : Frame p K) (a : K) : frattini (G C a) = Z C a := by
  apply le_antisymm
  · intro x hx
    apply memZ.mpr
    constructor
    · let f : G C a →* Multiplicative (ZMod p) :=
        { toFun := fun y => Multiplicative.ofAdd y.t
          map_mul' := fun _ _ => rfl
          map_one' := rfl }
      exact frattini_test f hx
    by_contra hn
    obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one (ZMod p) hn
    let f : G C a →* Multiplicative (ZMod p) :=
      { toFun := fun y => Multiplicative.ofAdd (L (C.top y.v))
        map_mul' y z := by rw [top_mul,map_add]; rfl
        map_one' := by rw [v_one,map_zero,map_zero]; rfl }
    have hh : L (C.top x.v) = 0 := frattini_test f hx
    exact one_ne_zero (hL.symm.trans hh)
  rw [frattini,Order.radical]
  refine le_iInf fun M => le_iInf fun hm => ?_
  rintro _ ⟨z,rfl⟩
  by_contra hz
  obtain ⟨f,hf,_⟩ := Tests.Character.from_maximal (p_group C a) hm hz
  obtain ⟨v,hv⟩ := C.onto z
  have hp (k : ℕ) : f.val ((inc C a v)^k) = k • f.val (inc C a v) := by
    induction k with
    | zero => rw [pow_zero,f.one,zero_smul]
    | succ k ih => rw [pow_succ,f.mul,ih,succ_nsmul]
  have e := hp p
  rw [inc_p,hv,hf,nsmul_eq_mul,ZMod.natCast_self,zero_mul] at e
  exact one_ne_zero e

end G
end TwoProfiles.Siblings
