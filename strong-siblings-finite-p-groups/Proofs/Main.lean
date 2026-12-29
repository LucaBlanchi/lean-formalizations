module
public import Proofs.Strong
@[expose] public section
noncomputable section
namespace StrongSiblings
open Data Data.G

theorem sharp (p n : ℕ) [Fact p.Prime] (hn : 3 ≤ n) :
    ∃ m : ℕ, SiblingFamily p n m ∧
      p^(n-3) ≤ m * Nat.gcd n (p * (p^2-1)) ∧ m ≤ p^(n-3) := by
  let K := GaloisField p n
  let _ := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by omega
  have hr : Module.finrank (ZMod p) K = n := GaloisField.finrank p hn0
  have hc : Nat.card K = p^n := GaloisField.card p n hn0
  obtain ⟨D⟩ := data_exists (p := p) (K := K) (by omega)
  have hd : 3 ≤ D.B.dim := D.B.finrank ▸ (hr.symm ▸ hn)
  have hp : 0 < p^3 := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨Nat.card (Family D),family D n hc,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hp
    have H := lower D hd
    unfold Data.G.multiplicity Data.bound at H
    rw [hc,hr] at H
    rw [← pow_add,Nat.sub_add_cancel hn]
    exact H
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← pow_add,Nat.sub_add_cancel hn,← hc]
  exact upper D hd

theorem unbounded (p N : ℕ) [Fact p.Prime] :
    ∃ n m : ℕ, N ≤ m ∧ SiblingFamily p n m := by
  have hp := (Fact.out : p.Prime)
  have he : 0 < p*(p^2-1) := Nat.mul_pos hp.pos (Nat.sub_pos_of_lt
    (one_lt_pow₀ hp.one_lt (by decide)))
  obtain ⟨n,h,hn⟩ := Nat.exists_infinite_primes (p*(p^2-1)+N+3)
  obtain ⟨m,hm,hl,hu⟩ := sharp p n (by omega)
  have hcop := (hn.coprime_iff_not_dvd).mpr (show ¬n ∣ p*(p^2-1) from
    fun hd => by have := Nat.le_of_dvd he hd; omega)
  rw [hcop.gcd_eq_one,mul_one] at hl
  have H : n-3 < p^(n-3) := Nat.lt_pow_self hp.one_lt
  exact ⟨n,m,by omega,hm⟩

