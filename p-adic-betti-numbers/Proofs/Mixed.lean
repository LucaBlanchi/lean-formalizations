module

public import Proofs.JointQuotient

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers Affine Classical

variable {p m N : ℕ} [hp : Fact p.Prime] {H : Type} [Group H]
    (q : Big p →* H) (hq : Function.Surjective q)
    (e : filtration p N ≤ q.ker) (t : q.ker ≤ filtration p m)
    (θ : Source (clean p) →* Congruence.P p) (hθ : Good θ)
    (r : ℕ) (b w u v : ℤ_[p])

lemma ne_card (K : Type) [Field K] [NeZero (p : K)] [Fintype H] (h : IsPGroup p H) :
    NeZero (Fintype.card H : K) := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp h
  exact ⟨by rw [← Nat.card_eq_fintype_card,hk,Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩

include hq e in
lemma finite_quot : Finite H ∧ IsPGroup p H := by
  obtain ⟨F,hF,_⟩ := quotient_map (reduction p N) q (reduction_surj _) hq e
  exact ⟨Finite.of_surjective _ hF,(IsPGroup.iff_card.mpr (power_card N)).of_surjective F hF⟩

include hq e hθ

lemma joint_onto : Function.Surjective (q.comp (faith θ r b w u v)) := by
  obtain ⟨F,hF,h⟩ := quotient_map (reduction p N) q (reduction_surj _) hq e
  have E : q = F.comp (reduction p N) := MonoidHom.ext fun x => (h x).symm
  rw [E]
  exact hF.comp (levels_onto θ hθ r b w u v N)

lemma contains (i : Row (clean p)) :
    J q ≤ ((q.comp (faith θ r b w u v)).comp (leaf (word (clean p)) i)).range := by
  obtain ⟨F,_,h⟩ := quotient_map (reduction p N) q (reduction_surj _) hq e
  rintro _ ⟨s,rfl⟩
  obtain ⟨x,hx⟩ := hθ.2 N i (Congruence.red p N s)
  refine ⟨x,?_⟩
  change q (toFirst (clean p) (Covers.marking r b w u v) (leaf (word (clean p)) i x),
    θ (leaf (word (clean p)) i x)) = q (1,s)
  rw [toFirst_leaf,← h,← h (1,s)]
  exact congrArg F (Prod.ext rfl hx)

include t in
lemma mixed (K : Type) [Field K] [NeZero (p : K)] :
    ∃ k, m ≤ k ∧
      (bettiOne K (q.comp (faith θ r b w u v)).ker : ZMod (p^m)) =
      1 + (total K r b w u v k : ZMod (p^m)) := by
  have := normal q hq
  obtain ⟨fH,hP⟩ := finite_quot q hq e
  let := Fintype.ofFinite H
  let := Fintype.ofFinite (H ⧸ J q)
  let := Fintype.ofFinite (clean p)
  have h₁ : NeZero (Fintype.card (quotient q).ker : K) := ne_card K (hP.to_subgroup (quotient q).ker)
  have h₂ : NeZero (Fintype.card (H ⧸ J q) : K) := ne_card K (hP.of_surjective (quotient q) (QuotientGroup.mk'_surjective _))
  obtain ⟨B,hB⟩ := bridge q hq e t
  let τ := B.out ∘ Bridge.images N r b w u v
  have hτ : Function.Surjective (FreeGroup.lift τ) := by
    have H : FreeGroup.lift τ = B.out.comp (FreeGroup.lift (Bridge.images N r b w u v)) := by
      ext a : 1; simp [τ]
    rw [H]
    exact B.onto.comp (prime_mark _ _ _ _ _ _)
  have hc : (quotient q).comp (q.comp (faith θ r b w u v)) = toFirst (clean p) τ := by
    have E : τ = (projectD q) ∘ Covers.marking r b w u v := funext fun _ => hB _
    rw [E,← mapped]
    exact MonoidHom.ext fun x => through q _
  have hl (i : Row (clean p)) :
      (quotient q).ker ≤ ((q.comp (faith θ r b w u v)).comp (leaf (word (clean p)) i)).range := by
    rw [quotient,QuotientGroup.ker_mk']
    exact contains _ hq e θ hθ r b w u v i
  have h := @star_mod _ _ _ _ K _ _ _ _ _ (clean p) _ τ _ _ _ (quotient q) h₂
    (by convert h₁ using 3) clean_zero hτ
    (joint_onto _ hq e θ hθ r b w u v) (QuotientGroup.mk'_surjective _) hc hl
    (p^m) ((ZMod.natCast_eq_zero_iff _ _).mp B.order)
  obtain ⟨k,hm,hk,hk'⟩ := B.period
  refine ⟨k,hm,?_⟩
  rw [h,clean_rank]
  change 1 + (Module.finrank K (Expr.sol (system p) (B.op K r b w u v)) : ZMod (p^m)) = _
  rw [B.same (Bridge.basic hm hk) r b w u v hk' (Bridge.basic_period hm hk),Bridge.standard_rank]

end PadicBetti.Power
