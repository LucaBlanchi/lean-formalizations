module

public import Proofs.Classes
public import Proofs.SmallTests

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical Tests

def SiblingTuple (p n : ℕ) :=
  ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (X : I → Type)
    (_ : ∀ i, Group (X i)) (_ : ∀ i, Finite (X i)) (_ : ∀ i, Group.IsNilpotent (X i)),
    weight p n ≤ ((Nat.card I * (n * (p-1)) : ℕ) : ℤ) ∧
    (∀ i, Nat.card (X i) = p^(2*n+1) ∧ Group.nilpotencyClass (X i) = 2 ∧
      Monoid.exponent (X i) = p^2 ∧ ∃ V : Subgroup (X i), V.index = p ∧ IsMulCommutative V) ∧
    (∀ i j, i ≠ j → IsEmpty (X i ≃* X j)) ∧
    ∀ i j, SubMatching (X i) (X j) ∧ QuotMatching (X i) (X j) ∧
      ∀ (T : Type) [Group T] [Finite T], ¬p^(2*n+1) ∣ Nat.card T →
        hL (X i) T = hL (X j) T ∧ hR (X i) T = hR (X j) T

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

lemma both [Fintype K] (hn : 2 ≤ n) (h : finrank (ZMod p) K = n) (C : Frame p K)
    (x y : Degree p n K) :
    SubMatching (G C x.val) (G C y.val) ∧ QuotMatching (G C x.val) (G C y.val) := by
  have hn' : n-1+1 = finrank (ZMod p) K := by omega
  have hx : n-1 < (minpoly (ZMod p) x.val).natDegree := by rw [x.property]; omega
  have hy : n-1 < (minpoly (ZMod p) y.val).natDegree := by rw [y.property]; omega
  have fx := full_degree hn x
  have fy := full_degree hn y
  constructor
  · obtain ⟨e,he⟩ := matching hn' x.val y.val hx hy
    exact Arrangement.subgroup_match fx.ne_zero fy.ne_zero
      ⟨e,fun i => (transport C fx fy (he i)).some⟩
  · obtain ⟨d⟩ := exists_match hn' x.val y.val hx hy
    obtain ⟨d'⟩ := exists_match hn' y.val x.val hy hx
    exact DualMatch.quotient_matching fx.ne_zero fy.ne_zero C
      (dual_match d).some (dual_match d').some

theorem construct (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) : SiblingTuple p n := by
  let K := GaloisField p n
  let _ := Fintype.ofFinite K
  have h : finrank (ZMod p) K = n := GaloisField.finrank p (by omega)
  have he : n-1+1 = n := by omega
  obtain ⟨C,hC⟩ := Frame.exists_frame (h.trans he.symm)
  rw [he] at hC
  let I := Classes C n
  let X (i : I) := G C i.out.val
  obtain ⟨x⟩ := has_degree h
  have card (i : I) : Nat.card (X i) = p^(2*n+1) := by rw [G.card,hC,pow_succ]
  refine ⟨I,inferInstance,⟨Quotient.mk _ x⟩,X,fun _ => inferInstance,fun _ => inferInstance,
    fun _ => inferInstance,class_bound hn h C,?_,distinct C,?_⟩
  · intro i
    exact ⟨card i,G.class_two (full_degree hn i.out).ne_zero C,G.exponent _ _,
      G.V _ _,G.index _ _,G.abelian _ _⟩
  · intro i j
    obtain ⟨s,q⟩ := both hn h C i.out j.out
    refine ⟨s,q,fun T _ _ ht => ?_⟩
    have hi : ¬Nat.card (X i) ∣ Nat.card T := by rwa [card]
    have hj : ¬Nat.card (X j) ∣ Nat.card T := by rwa [card]
    exact ⟨s.left hi hj,q.right hi hj⟩

end TwoProfiles.Siblings
