module

public import Proofs.TwistCongruent
public import Mathlib.Algebra.Group.Conj

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable (ρ : Act G M) [AddGroup.FG M] {m : ℕ}

lemma periodic (hm : m ≠ 0) : ∃ k : ℕ, k ≠ 0 ∧ ∀ a : G, Congruent ρ (a^k) m := by
  let X := Modulo M m
  have : Finite X := mod_finite M hm
  have : Finite (AddMonoid.End X) := Finite.of_injective _ (DFunLike.coe_injective (F:=X →+ X))
  refine ⟨Nat.card (AddMonoid.End X)ˣ,Nat.card_pos.ne',?_⟩
  intro a; rw [cong_iff]
  have e : ((onMod ρ m).toHomUnits a) ^ Nat.card (AddMonoid.End X)ˣ = 1 := pow_card_eq_one'
  rw [← map_pow] at e
  exact congrArg Units.val e

lemma all_two (x : M) (h : ∀ i : ℕ, ∃ y, x = (2^(i+1):ℕ) • y) (f : M →+ ℚ) :
    f x = 0 := by
  obtain ⟨n,Z,_,_,⟨e⟩⟩ := decomposition M
  have hv : (e x).1 = 0 := by
    ext j
    let a := (e x).1 j
    let m := a.natAbs + 1
    obtain ⟨y,hy⟩ := h a.natAbs
    have hh : a = (2^m:ℕ) • (e y).1 j := congrArg (fun z : M => (e z).1 j)
      (hy.trans (by rfl)) |>.trans (by rw [map_nsmul]; rfl)
    change a = 0
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=↑(2^m : ℕ))
    · exact ⟨(e y).1 j,hh.trans (nsmul_eq_mul _ _)⟩
    simp only [Int.natAbs_natCast]
    exact (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self)
  have he : Nat.card Z • x = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero]
    apply Prod.ext
    · change Nat.card Z • (e x).1 = 0; rw [hv,smul_zero]
    exact card_nsmul_eq_zero'
  have he' := congrArg f he
  rw [map_nsmul,map_zero,nsmul_eq_mul] at he'
  exact (mul_eq_zero.mp he').resolve_left (by exact_mod_cast Nat.card_pos.ne')

lemma killed : ∃ k : ℕ, k ≠ 0 ∧ ∀ (a z : G) (l : ℕ), l ≠ 0 →
    z*a*z⁻¹ = a^(2^l) → ρ (a^k) = 1 := by
  obtain ⟨d,hd,hs⟩ := separator M
  obtain ⟨k,hk,hc⟩ := periodic ρ hd
  obtain ⟨r,hr,hb⟩ := periodic ρ (m:=2) (by decide)
  refine ⟨k*r,mul_ne_zero hk hr,?_⟩
  intro a z l hl he
  apply AddMonoidHom.ext
  intro x
  change op ρ _ x = x
  apply sub_eq_zero.mp; apply hs
  · have hh : z*a^(k*r)*z⁻¹ = (a^(k*r))^(2^l) := by
      rw [← conj_pow,he,← pow_mul,← pow_mul,Nat.mul_comm]
    have hc' : Congruent ρ (a^(k*r)) 2 := by rw [Nat.mul_comm,pow_mul]; exact cong_power ρ (hb _) _
    exact all_two _ (fun i => cong_rise ρ hc' hl hh i x)
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [pow_mul]
  obtain ⟨y,hy⟩ := cong_power ρ (hc a) r x
  exact ⟨y,hy.symm⟩

end ProfiniteFibres.Ordinary.Twisted
