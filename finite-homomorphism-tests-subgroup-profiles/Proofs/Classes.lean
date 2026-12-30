module

public import Proofs.Identify
public import Proofs.DegreeCount
public import Proofs.Transport

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical Polynomial Finset
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

lemma full_degree (hn : 2 ≤ n) (x : Degree p n K) : Full p x.val := by
  intro c hc
  have he := x.property
  rw [hc,minpoly.eq_X_sub_C,natDegree_X_sub_C] at he
  omega

def isoRel (C : Frame p K) (n : ℕ) : Setoid (Degree p n K) where
  r x y := Nonempty (G C x.val ≃* G C y.val)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Classes (C : Frame p K) (n : ℕ) := Quotient (isoRel C n)

lemma distinct (C : Frame p K) (x y : Classes C n) (hne : x ≠ y) :
    IsEmpty (G C x.out.val ≃* G C y.out.val) :=
  ⟨fun e => hne (x.out_eq.symm.trans ((Quotient.sound (s := isoRel C n) ⟨e⟩).trans y.out_eq))⟩

variable [Finite K]

lemma fiber_bound (hn : 2 ≤ n) (h : finrank (ZMod p) K = n) (C : Frame p K)
    (y : Classes C n) :
    Nat.card {x : Degree p n K // Quotient.mk (isoRel C n) x = y} ≤ n*(p-1) := by
  let A := {x : Degree p n K // Quotient.mk (isoRel C n) x = y}
  let P (c : (ZMod p)ˣ) := minpoly (ZMod p) ((c : ZMod p) • y.out.val)
  have hk : p < Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,h]
    exact lt_self_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hroot (x : A) : ∃ c : (ZMod p)ˣ, x.val.val ∈ (P c).rootSet K := by
    obtain ⟨e⟩ : Nonempty (G C x.val.val ≃* G C y.out.val) :=
      Quotient.exact (x.property.trans y.out_eq.symm)
    obtain ⟨c,S,hi,he⟩ := G.identify (full_degree hn x.val).ne_zero
      (full_degree hn y.out).ne_zero hk e
    exact ⟨c,mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
      G.same_root S hi he⟩⟩
  choose f hf using hroot
  have hle (c : (ZMod p)ˣ) : Nat.card {x : A // f x = c} ≤ n := by
    let j (t : {x : A // f x = c}) : (P c).rootSet K :=
      ⟨t.val.val.val,by simpa only [t.property] using hf t.val⟩
    have inj : Function.Injective j :=
      fun x y he => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : (P c).rootSet K => z.val) he)))
    refine (Nat.card_le_card_of_injective _ inj).trans ?_
    rw [Nat.card_coe_set_eq]
    exact (ncard_rootSet_le _ _).trans ((minpoly.natDegree_le _).trans_eq h)
  rw [Tests.card_sum f]
  refine (sum_le_sum (s := univ) (fun c _ => hle c)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_units,ZMod.card,mul_comm]

lemma class_bound (hn : 2 ≤ n) (h : finrank (ZMod p) K = n) (C : Frame p K) :
    weight p n ≤ ((Nat.card (Classes C n) * (n * (p-1)) : ℕ) : ℤ) := by
  let _ := Fintype.ofFinite (Classes C n)
  rw [count_degree (by omega) h,Int.ofNat_le,Tests.card_sum (Quotient.mk (isoRel C n))]
  refine (sum_le_sum (s := univ) (fun i _ => fiber_bound hn h C i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]

end TwoProfiles.Siblings
