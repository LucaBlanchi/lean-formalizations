module

public import Proofs.PlaneSmall

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {T : Type} [Group T]

namespace H
open scoped commutatorElement

lemma lift_le [Finite T] [Finite K] (h : Nat.card K = p^n) (ha : Full p a) (hb : Full p b)
    (d : Match (ZMod p) a b) (ht : ¬p^(threshold p n) ∣ Nat.card T) (q : T →* D p) :
    Nat.card (Lifts a q) ≤ Nat.card (Lifts b q) := by
  by_cases hs : Function.Surjective q
  · obtain ⟨x,hx⟩ := hs (i p)
    obtain ⟨y,hy⟩ := hs (j p)
    let e := Equiv.ofBijective d.mate ⟨d.inj,Finite.injective_iff_surjective.mp d.inj⟩
    let _ := Fintype.ofFinite (Submodule (ZMod p) K)
    rw [card_sum (fun f : Lifts a q => W f.val),card_sum (fun f : Lifts b q => W f.val)]
    conv_rhs => rw [← Equiv.sum_comp e]
    apply Finset.sum_le_sum
    intro w _
    let A := {f : Lifts a q // W f.val = w}
    let B := {f : Lifts b q // W f.val = e w}
    have fx (f : A) : (f.val.val x).d = i p := (f.val.property x).trans hx
    have fy (f : A) : (f.val.val y).d = j p := (f.val.property y).trans hy
    have hn (f : A) : w ≠ ⊤ := by
      rw [← f.property]
      exact proper h _ (by simpa only [f.val.property] using hs : Function.Surjective
        (fun t => (f.val.val t).d)) ht
    have he (f : A) : ∀ z ∈ W f.val.val, d.S w (a*z) = b * d.S w z := by
      rw [f.property]; exact d.intertwine _ (hn f)
    let g (f : A) : B :=
      ⟨⟨shifted f.val.val x y (d.S w) b (fx f) (fy f) (he f),f.val.property⟩,
        shifted_W _ _ _ _ _ (fx f) (fy f) (he f) (by rw [f.property]; exact d.mem w)⟩
    apply Nat.card_le_card_of_injective g
    intro f f' heq
    exact Subtype.ext (Subtype.ext (adjust_inj _ _ _ _ _ _ (fx f)
      (congrArg (fun z : B => fun t => z.val.val t) heq)))
  exact low_lifts ha hb q hs

theorem lifts [Finite T] [Fintype K] (hn : 2 ≤ n) (h : finrank (ZMod p) K = n)
    (x y : Degree p n K) (ht : ¬p^(threshold p n) ∣ Nat.card T) (q : T →* D p) :
    Nat.card (Lifts x.val q) = Nat.card (Lifts y.val q) := by
  have hc : Nat.card K = p^n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,h]
  have e : n-1+1 = finrank (ZMod p) K := by omega
  have hx : n-1 < (minpoly (ZMod p) x.val).natDegree := by rw [x.property]; omega
  have hy : n-1 < (minpoly (ZMod p) y.val).natDegree := by rw [y.property]; omega
  exact le_antisymm (lift_le hc (full_degree hn x) (full_degree hn y)
    (exists_match e _ _ hx hy).some ht q)
    (lift_le hc (full_degree hn y) (full_degree hn x) (exists_match e _ _ hy hx).some ht q)

lemma lift_count [Finite T] [Finite K] [Fintype (T →* D p)] (a : K) :
    hL (H p a) T = ∑ q : T →* D p, Nat.card (Lifts a q) := by
  rw [hL,card_sum (fun f : T →* H p a => (proj p a).comp f)]
  exact Finset.sum_congr rfl fun _ _ => Nat.card_congr (Equiv.subtypeEquivRight
    fun _ => ⟨fun h t => DFunLike.congr_fun h t,fun h => MonoidHom.ext h⟩)

theorem left [Finite T] [Fintype K] (hn : 2 ≤ n) (h : finrank (ZMod p) K = n)
    (x y : Degree p n K) (ht : ¬p^(threshold p n) ∣ Nat.card T) :
    hL (H p x.val) T = hL (H p y.val) T := by
  let _ := Fintype.ofFinite (T →* D p)
  rw [lift_count,lift_count]
  exact Finset.sum_congr rfl fun q _ => lifts hn h x y ht q

end H
end TwoProfiles.Planes
