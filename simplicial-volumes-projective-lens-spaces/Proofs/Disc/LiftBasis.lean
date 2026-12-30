module

public import Proofs.Disc.LiftWords

/-! The carry test kills the two mixed terms in every prism. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {s : ℕ} [NeZero s]

lemma spun_degree (p s : ℕ) [Fact p.Prime] [NeZero s] :
    pair (allowed_odd 1 (p*s)) 3 (tests (fun _ : Fin 1 => false)) (spunCycle p s) = 1 := by
  rw [spunCycle,map_sum]
  refine Eq.trans ?_ (std_test (Fact.out : p.Prime).one_lt (ZMod.natCast_self p)
    (fun _ : Fin 1 => false))
  rw [stdSum]
  apply sum_congr rfl
  intro i _
  have g : digit (injectLabel s (1:ZMod p)) 1 = digit 1 (injectLabel s (1:ZMod p)) := by
    unfold digit;rw [add_comm]
  have e : (1:ZMod (p*s)).val = 1 :=
    ZMod.val_one'' (order_gt (p:=p) (dvd_mul_right _ _)).ne'
  have f : (1:ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).one_lt.ne'
  rw [pair_hopf]
  simp only [stdSum,tests,front,tile,inject_digit,g,e,f,sub_add_cancel]

lemma spun_basis (p s : ℕ) [Fact p.Prime] [NeZero s] : Basis Set.univ (spunCycle p s) := by
  let l : Local (ZMod p) p := ⟨RingHom.id _,fun _ t => isUnit_iff_ne_zero.mpr t⟩
  apply l.basis (dvd_mul_right _ _) (fun _ => false) (spun_closed _ _)
  rw [spun_degree];exact isUnit_one

lemma spun_width (p s : ℕ) [Fact p.Prime] [NeZero s] :
    (spunCycle p s).support.card ≤ p*3 := by
  apply (card_sum _).trans
  calc
    _ ≤ ∑ _i : ZMod p, 3 := by
      apply sum_le_sum
      intro i _
      unfold hopfPrism
      apply (card_add _ _).trans
      rw [sub_eq_add_neg]
      apply Nat.add_le_add _ (card_cell _)
      apply (card_add _ _).trans
      rw [Finsupp.support_neg]
      exact Nat.add_le_add (card_cell _) (card_cell _)
    _ = _ := by simp [ZMod.card]

end CyclicBar.Geo
