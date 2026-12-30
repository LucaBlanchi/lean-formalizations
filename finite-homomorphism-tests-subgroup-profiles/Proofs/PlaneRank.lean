module

public import Proofs.PlaneSize

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {T : Type} [Group T]

namespace H
open scoped commutatorElement

def threshold (p n : ℕ) := if p = 2 then 2*n-1 else 2*n+2

lemma odd_full (hp : p ≠ 2) (f : T →* H p a) (hs : Function.Surjective fun t => (f t).d)
    (hw : W f = ⊤) : Function.Surjective f := by
  obtain ⟨x,hx⟩ := hs (i p)
  dsimp only at hx
  have cut (u : K) : ∃ t, (f t).d = 1 ∧ (f t).u = u := by
    obtain ⟨t,ht,hu⟩ := (show u ∈ W f by rw [hw]; trivial)
    exact ⟨t,ht.resolve_left hp,hu⟩
  have low (v : K) : z p a v ∈ f.range := by
    obtain ⟨t,ht,hu⟩ := cut v
    refine ⟨⁅x,t⁆,?_⟩
    rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
      ← commutatorElement_def,comm,hx,ht,hu,lin_i,lin_one,one_mul,zero_mul,sub_zero]
  intro y
  obtain ⟨w,hw⟩ := hs y.d
  obtain ⟨t,ht,hu⟩ := cut (y.u - (f w).u)
  obtain ⟨g,hg⟩ := low (y.v - (f (t*w)).v)
  refine ⟨g*(t*w),?_⟩
  rw [map_mul,hg]
  apply H.ext
  · simp [z,map_mul,hu]
  · simp [z]
  · simp [z,map_mul,ht,hw]

lemma proper [Finite K] (h : Nat.card K = p^n)
    (f : T →* H p a) (hs : Function.Surjective fun t => (f t).d)
    (ht : ¬p^(threshold p n) ∣ Nat.card T) : W f ≠ ⊤ := by
  intro hw
  apply ht
  by_cases hp : p = 2
  · obtain ⟨x,hx⟩ := hs (i p)
    have le := binary_image hp f x hx hw
    have hd := f.range.card_subgroup_dvd_card
    rw [card h] at hd
    obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
    rw [h,he,← pow_add,← pow_succ] at le
    have hle := (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp le
    have hk : threshold p n ≤ k := by rw [threshold,ite_eq_left hp]; omega
    exact dvd_trans ((pow_dvd_pow p hk).trans he.symm.dvd) (Subgroup.card_range_dvd f)
  · rw [threshold,ite_eq_right hp,← card h a]
    exact Subgroup.card_dvd_of_surjective f (odd_full hp f hs hw)

end H
end TwoProfiles.Planes
