module
public import Proofs

@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
theorem tuplePair (l : ℕ) (h : 7 ≤ l) : Witness ((l-1)/2) l := by
  exact binary l h

theorem lower (l k : ℕ) (h : 7 ≤ l) (hk : k < (l+1)/2) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
      Fintype.card G = 2^l ∧ Fintype.card H = 2^l ∧ IsEmpty (G ≃* H) ∧ Profiles k G H := by
  exact obstruction l k h hk

section
variable {U V : Type} [Group U] [Group V] [Finite U] [Finite V]
theorem upper (n : ℕ) (g : Nat.card U = 2^n) (h : Nat.card V = 2^n)
    (p : Profiles n U V) : Nonempty (U ≃* V) := by
  exact determined n g h p

end

open Tests

theorem finiteTests (Q : Type) [Group Q] [Finite Q] (m : ℕ) (hm : 1 ≤ m) :
    List.TFAE [Family Q m hL, Family Q m hR, Mixed Q m, SylowCondition Q m,
      FiniteRepType (MonoidAlgebra (ZMod m) Q)] := by
  exact criterion (Nat.ne_of_gt hm)

theorem counterexamples (Q : Type) [Group Q] [Finite Q] (m : ℕ) (hm : 1 ≤ m)
    (h : ¬ SylowCondition Q m) : Failures Q m := by
  exact counterfamilies (Nat.ne_of_gt hm) h

theorem siblings (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) : Siblings.SiblingTuple p n := by
  exact Siblings.construct p n hn

open Siblings Characters

theorem powerMaps {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Finite K] {a b : K} {X Y : Type} [Group X] [Group Y] (hn : 2 ≤ n)
    (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : Model e a X) (hy : Model e b Y) (h : PowerTables X Y) : Nonempty (X ≃* Y) := by
  exact rigid hn e ha hb hx hy h

open Families

theorem planeTests {p n c : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Finite K] {Q : Type} [Group Q] [Finite Q] (hn : 2 ≤ n) (h : Module.finrank (ZMod p) K = n)
    (R : Subgroup Q) (t : R →* Planes.D p) (ht : Function.Surjective t) (hc : Nat.card Q < p^c) :
    Quantitative p n c (if p = 2 then 2*n-1 else 2*n+2) (2*n+2) p R t (planeAction p (E := K)) := by
  exact Families.Pencil.planeTests hn h R t ht hc

theorem cyclicTests {p n c : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Finite K] {Q : Type} [Group Q] [Finite Q] (hn : 2 ≤ n)
    (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K) (R : Subgroup Q) (t : R →* Multiplicative (ZMod p))
    (ht : Function.Surjective t) (hc : Nat.card Q < p^c) :
    Quantitative p n c (2*n+1) (2*n+1) (p^2) R t (cyclicAction e) := by
  exact Families.Pencil.cyclicTests hn e R t ht hc

theorem sharpPair (n : ℕ) (hn : 6 ≤ n) : Planes.SharpPair n := by
  exact Planes.Cut.sharp n hn

end TwoProfiles
