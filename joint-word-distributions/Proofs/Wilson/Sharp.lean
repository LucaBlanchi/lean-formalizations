module
public import Proofs.Wilson.Count
public import Proofs.Wilson.Hyperplane
public import Proofs.Wilson.Weights
public import Proofs.Wilson.Size
public import Proofs.Reconstruct.Recognition
public import Mathlib.FieldTheory.Finite.GaloisField
@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

theorem apart {p e : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (he : 5 ≤ e)
    (K : Type) [Field K] [Algebra (ZMod p) K] [Finite K] (hK : Nat.card K = p^e)
    (hd : finrank (ZMod p) K = e) {L : Dual (ZMod p) K} (hl : L ≠ 0) :
    ∃ a b : K, Outside (ZMod p) a ∧ Outside (ZMod p) b ∧
      IsEmpty (Box (net L a) ≃* Box (net L b)) := by
  have hc := numerical p e hp he
  have hex : 0 < Nat.card {b : K // Outside (ZMod p) b} := by
    rw [outside_card,hK,Nat.card_zmod]
    exact Nat.pos_of_ne_zero fun eq => by rw [eq,zero_mul] at hc; omega
  obtain ⟨a,ha⟩ := (Nat.card_pos_iff.mp hex).1.some
  by_contra! h
  have hh : ∀ b : K, Outside (ZMod p) b → ∃ T, fits L a b T := by
    intro b hb
    have ex : Nonempty (Box (net L a) ≃* Box (net L b)) := h a b ha hb
    obtain ⟨P,T,hi,ht⟩ := iso_carries (notTwo hp) (nd hl b) (nd hl a) ex.some.symm
    exact ⟨T,LinearEquiv.ofInjectiveEndo P hi,ht⟩
  have bad := count hl a hh
  rw [hK,Nat.card_zmod,hd] at bad
  exact hc.not_ge bad

attribute [local instance] ZMod.algebra

theorem sharp_variables (p e : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (he : e.Prime) (he5 : 5 ≤ e) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      Nat.card G = p^(2*e+2) ∧ Nat.card H = p^(2*e+2) ∧ IsEmpty (G ≃* H) ∧
      (∀ s < 2*e, ∀ r, ∀ w : Words s r, prob G w = prob H w) ∧
      ∃ w : Words (2*e) 2, (∀ i, w i ∈ Reconstruct.simpleWords (2*e)) ∧ prob G w ≠ prob H w := by
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p e
  have hK : Nat.card K = p^e := GaloisField.card p e he.ne_zero
  have hd : finrank (ZMod p) K = e := by
    apply Nat.pow_right_injective hp.one_lt
    change p ^ finrank (ZMod p) K = p ^ e
    rw [← hK,card_space (ZMod p) K,Nat.card_zmod]
  let D : K ≃ₗ[ZMod p] Dual (ZMod p) K :=
    LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
  let L := D 1
  have hl : L ≠ 0 := by unfold L; rw [← map_zero D]; exact D.injective.ne one_ne_zero
  obtain ⟨a,b,ha,hb,hne⟩ := apart hp3 he5 K hK hd hl
  obtain ⟨cg,clg,dg,qg,eg⟩ := sizes hp3 hK hl ha
  obtain ⟨ch,clh,dh,qh,eh⟩ := sizes hp3 hK hl hb
  let : Finite (Dual (ZMod p) (ZMod p × ZMod p)) := Module.finite_of_finite (ZMod p)
  refine ⟨Box (net L a),Box (net L b),inferInstance,inferInstance,inferInstance,inferInstance,
    cg,ch,hne,?_,?_⟩
  · intro s hs r w
    let : Finite (Dual (ZMod p) (K × K)) := Module.finite_of_finite (ZMod p)
    apply law_eq _ (localIso hl (hd.symm ▸ he) ha hb) w
    rw [finrank_prod,hd,← two_mul]
    exact hs
  · by_contra! no
    exact hne.false (Reconstruct.recognition clg.le clh.le eg eh dg.le dh.le qg.le qh.le
      (cg.trans ch.symm) no).some

end WordTests.Wilson
