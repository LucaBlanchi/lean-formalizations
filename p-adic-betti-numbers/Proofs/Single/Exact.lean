module

public import Proofs.Single.Onto

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]
open Covers Affine
variable (hs : 2 ≤ s)
variable {H : Type} [Group H] {N m : ℕ} (q : Space p s →* H) (hq : Function.Surjective q)
    (hi : stage p hs N ≤ q.ker) (lo : q.ker ≤ stage p hs m)

variable (π : M p s →* Layer p s) (hπ : Function.Surjective π)
    (ht : ∀ g : M p s, proj p (3*s) g.val = 1 → π g = 1)
    (hm : 3*s ≤ m)
    {Y I U : Type} [Fintype Y] [Fintype U]
    (F : Y → C (Tokens p) (Layer p s) I)
    (keep : I → Prop) (r : ℕ) (b w u v : ℤ_[p])
    (θ : GroupOf U (column F).word →* Space p s)
    (hf : fitting p (dense p s) π (invmark (mark (Covers.marking r b w u v) keep)) (column F) θ)

variable (c a : ℕ) [Fintype I]

def calibrated : Prop :=
  ∀ (K B : Type) [Field K] [Group B] [Fintype B] [NeZero (p : K)] (ρ : Tokens p → B),
    Function.Surjective (FreeGroup.lift ρ) →
    Module.finrank K (action K (mark ρ keep) F).range +
      (c * Module.finrank K (Expr.sol (system p) (Expr.trans K ρ)) + a) =
      Fintype.card (B × Layer p s)

theorem devices {d a : ℕ} (p : ℕ) [hp : Fact p.Prime] (ha : a < p^(2*d+1))
    (j : Variables p ↪ Fin (p^(d+1))) [Fintype (system p)] :
    ∃ k : Digits p d → Prop, calibrated (check (device j) (system p)) k
      (factor p d) (1 + (p-1)*a) := by
  obtain ⟨k,hk⟩ := encoded a ha
  refine ⟨k,?_⟩
  intro K B _ _ _ _ ρ hρ
  have : NeZero (Nat.card (Aux p d) : K) := by
    refine ⟨?_⟩
    rw [Heis.size,Nat.card_eq_fintype_card,ZMod.card,Nat.cast_pow,Nat.cast_pow]
    exact pow_ne_zero _ (pow_ne_zero _ (NeZero.ne _))
  exact hk _ K B _ j _ ρ hρ

variable (hc : calibrated F keep c a)
include hq hi lo hπ ht hm hf hc in
theorem exact_at (K : Type) [Field K] [NeZero (p : K)] :
    ∃ k, m ≤ k ∧ (bettiOne K (q.comp θ).ker : ZMod (p^m)) =
      1 + (c * (Affine.total K r b w u v k : ZMod (p^m)) + a) := by
  obtain ⟨hH,hg⟩ := finite_stage hs q hq hi
  have hd := deep_stage hs q lo π ht hm
  have := normal q hq
  obtain ⟨t,hsu,hv⟩ := divide π q (front q) hq (ontoD q hq) hπ hd (eq_front q)
  let := Fintype.ofFinite H
  let := Fintype.ofFinite (H ⧸ part q)
  have hn := Power.ne_card K (hg.to_subgroup t.ker)
  obtain ⟨B,hB⟩ := bridge hs q hq hi lo
  have hj : p^m ∣ Fintype.card H := by
    apply dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp B.order)
    simpa only [Nat.card_eq_fintype_card] using
      Subgroup.card_dvd_of_surjective (frontMap q) (QuotientGroup.mk'_surjective _)
  have hx := front_onto hs q hq hi lo r b w u v
  have hu := cost _ _ _ _ t _ _ _ _ hf hv hg hd (approximate hs q hi) hx hsu K (hnz := by convert hn using 3)
    _ _ hj (hc K _ _ hx)
  obtain ⟨k,hk,hk',hp'⟩ := B.period
  refine ⟨k,hk,?_⟩
  have he : front q ∘ Covers.marking r b w u v = B.out ∘ Bridge.images N r b w u v :=
    funext fun _ => (hB _).symm
  rw [hu,Nat.cast_add,Nat.cast_mul,he]
  change 1 + (c * (Module.finrank K (Expr.sol (system p) (B.op K r b w u v)) : ZMod (p^m)) + a) = _
  rw [B.same (Bridge.basic hk hk') r b w u v hp' (Bridge.basic_period hk hk'),Bridge.standard_rank]

end Local
end PadicBetti.Single
