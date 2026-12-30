module

public import Proofs.PlaneLift

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {T : Type} [Group T]

namespace H
open scoped commutatorElement

abbrev Lifts (a : K) (q : T →* D p) :=
  {f : T →* H p a // ∀ t, (f t).d = q t}

lemma line_D (B : Subgroup (D p)) (hb : B ≠ ⊤) {g : D p} (hg : g ∈ B) (hn : g ≠ 1) :
    ∀ x ∈ B, ∃ n : ℕ, g^n = x := by
  have hc : Nat.card (D p) = p^2 := by
    change Nat.card (ZMod p × ZMod p) = _
    rw [Nat.card_prod,Nat.card_zmod,pow_two]
  have lt := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hb)
  rw [Subgroup.card_top,hc] at lt
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (B.card_subgroup_dvd_card.trans hc.dvd)
  have he : Nat.card (Subgroup.zpowers g) = p := by
    rw [Nat.card_zpowers]
    apply orderOf_eq_prime _ hn
    apply Multiplicative.toAdd.injective
    change p • g.toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  have le : Subgroup.zpowers g ≤ B := Subgroup.zpowers_le.mpr hg
  have eq : Subgroup.zpowers g = B := by
    by_contra hne
    have low := Subgroup.card_lt_of_lt (lt_of_le_of_ne le hne)
    rw [he,h] at low
    rw [h] at lt
    have hk' : k ≤ 1 := by
      by_contra! hh
      have : k = 2 := by omega
      rw [this] at lt
      exact lt_irrefl _ lt
    exact low.not_ge ((pow_le_pow_right₀ (Fact.out : p.Prime).one_lt.le hk').trans_eq (pow_one _))
  intro x hx
  rw [← eq] at hx
  exact mem_powers_iff_mem_zpowers.mpr hx

lemma lin_pow (x : D p) (a : K) (n : ℕ) : lin a (x^n) = n • lin a x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,lin_mul,ih,succ_nsmul]

lemma ratio (ha : Full p a) (hb : Full p b) (q : T →* D p) (h : ¬Function.Surjective q) :
    ∃ c : K, c ≠ 0 ∧ ∀ t, lin b (q t) * c = lin a (q t) := by
  by_cases hz : ∀ t, q t = 1
  · exact ⟨1,one_ne_zero,fun t => by rw [hz,lin_one,lin_one,zero_mul]⟩
  push Not at hz
  obtain ⟨z,hz⟩ := hz
  have he := (lin_zero hb (q z)).not.mpr hz
  refine ⟨lin a (q z) / lin b (q z),div_ne_zero ((lin_zero ha _).not.mpr hz) he,fun t => ?_⟩
  obtain ⟨n,hn⟩ := line_D q.range (mt MonoidHom.range_eq_top.mp h) ⟨z,rfl⟩ hz
    (q t) ⟨t,rfl⟩
  rw [← hn,lin_pow,lin_pow,smul_mul_assoc,mul_div_cancel₀ _ he]

lemma low_lifts [Finite K] [Finite T] (ha : Full p a) (hb : Full p b)
    (q : T →* D p) (h : ¬Function.Surjective q) :
    Nat.card (Lifts a q) ≤ Nat.card (Lifts b q) := by
  obtain ⟨c,hc,he⟩ := ratio ha hb q h
  let g (f : Lifts a q) : Lifts b q := ⟨{
    toFun t := ⟨c*(f.val t).u,(f.val t).v,q t⟩
    map_one' := by apply H.ext <;> simp
    map_mul' x y := by
      apply H.ext
      · simp [mul_add]
      · simp only [map_mul,v_mul,f.property,← mul_assoc,he]
      · exact map_mul _ _ _ },fun _ => rfl⟩
  apply Nat.card_le_card_of_injective g
  intro f f' hh
  apply Subtype.ext
  apply MonoidHom.ext
  intro t
  have ht := congrArg (fun z : Lifts b q => z.val t) hh
  exact H.ext (mul_left_cancel₀ hc (congrArg H.u ht)) (congrArg (fun z : H p b => z.v) ht)
    ((f.property t).trans (f'.property t).symm)

end H
end TwoProfiles.Planes
