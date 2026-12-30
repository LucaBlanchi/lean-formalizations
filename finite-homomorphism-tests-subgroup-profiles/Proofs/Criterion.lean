module

public import Proofs.Models
public import Proofs.Cyclic
public import Proofs.Coinduce
public import Proofs.Negative
public import Mathlib.Tactic.TFAE

@[expose] public noncomputable section

namespace TwoProfiles.Tests

variable {Q : Type} [Group Q] [Finite Q] {m : ℕ}

namespace Act

omit [Finite Q] in
lemma Killed.dvd {A : Act Q} {n : ℕ} (h : A.Killed n) (hd : n ∣ m) : A.Killed m := by
  obtain ⟨k,rfl⟩ := hd
  intro x
  rw [pow_mul,h x,one_pow]

theorem sylow_of_bounded (hb : Bounded Q m) : SylowCondition Q m := by
  intro p hp hd P
  obtain ⟨n,h⟩ := hb.subgroup P.toSubgroup
  constructor
  · intro hm
    by_contra hn
    have := not_subsingleton_iff_nontrivial.mp hn
    obtain ⟨b,x,hx⟩ := Character.single P.isPGroup'
    let A := Layers.square p n
    let a := Character.zero P p
    have hs := h (A.act a b) ((Layers.square_killed (n := n) a b).dvd hm)
      (Layers.square_indec b hx)
    exact (Nat.not_lt_of_le hs) (A.large a b)
  · intro _
    by_contra hn
    obtain ⟨a,b,x,y,h1,h2,h3,h4⟩ := Character.pair P.isPGroup' hn
    let A := Layers.plane p n
    have hs := h (A.act a b) ((Layers.plane_killed (n := n) a b).dvd hd)
      (A.indec a b (Or.inl ⟨x,h1,h2⟩) ⟨y,h3,h4⟩)
    exact (Nat.not_lt_of_le hs) (A.large a b)

end Act

theorem criterion (hm : m ≠ 0) : List.TFAE
    [Family Q m hL, Family Q m hR, Mixed Q m, SylowCondition Q m,
      FiniteRepType (MonoidAlgebra (ZMod m) Q)] := by
  tfae_have 1 → 3 := Family.left
  tfae_have 2 → 3 := Family.right
  tfae_have 3 → 4 := fun h => Act.sylow_of_bounded ((mixed_iff hm).mp h)
  tfae_have 4 → 5 := fun h => finite_type_iff.mpr (Act.bounded_of_sylow hm h)
  tfae_have 5 → 1 := fun h => (positive hm (finite_type_iff.mp h)).1
  tfae_have 5 → 2 := fun h => (positive hm (finite_type_iff.mp h)).2
  tfae_finish

theorem counterfamilies (hm : m ≠ 0) (h : ¬ SylowCondition Q m) : Failures Q m :=
  negative hm (fun hb => h (Act.sylow_of_bounded hb))

end TwoProfiles.Tests
