module

public import Matrices.TupleBoxSieve
public import Matrices.PrimeDecay
public import Mathlib.Tactic.GCongr

@[expose] public section


open Real Matrix Finset
namespace Matrices

variable {I : Type*} [Fintype I]

def tuplePrimeThreshold (k : I → ℕ) := 2 * (∑ i, k i) ^ 2 + 1

theorem tupleDelta_pos (k : I → ℕ) : 0 < tupleDelta k := by
  have hd : 1 < tupleDenom k := by
    have h : 0 < ∏ i, k i ^ k i := by
      apply Finset.prod_pos
      intro i _
      cases k i with
      | zero => simp
      | succ n => positivity
    have h1 : 1 < 2 ^ (Fintype.card I + 1) := Nat.one_lt_pow (by omega) (by decide)
    exact h1.trans_le (Nat.le_mul_of_pos_right _ h)
  have he : (1:ℝ) < tupleDenom k := by exact_mod_cast hd
  exact sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_one he |>.trans_eq one_div_one)

/-- Uniform exceptional count in every diagonal-entry box of sufficient width. -/
theorem tuple_box_decay (k : I → ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : ℝ}, 0 < T → 16 * log (2 * (tuplePrimeThreshold k : ℝ)) ≤ log T →
      ∀ (s : Finset (∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ))
        (R : ∀ i, Fin (k i) → Fin (k i) → ℝ),
      (∀ i j l, T ^ ((1:ℝ)/4) ≤ R i j l) →
      (∀ A ∈ s, ∀ i j l, |(A i j l : ℝ)| ≤ R i j l) →
      (∀ A ∈ s, ¬ FullJointGalois k (fun i => (A i).charpoly)) →
      (s.card : ℝ) ≤ ((∏ i, (k i).factorial : ℕ) : ℝ) *
        (exp (-c * sqrt (log T)) * 3 ^ (∑ i, k i ^ 2) * ∏ i, ∏ j, ∏ l, R i j l) := by
  classical
  obtain ⟨c,hc,h⟩ := prime_sqrt_decay (tuplePrimeThreshold k) (Nat.succ_pos _)
    (tupleDelta_pos k) (tupleDelta_lt_one k)
  refine ⟨c,hc,fun {T} hT hl s R hR hs ha => ?_⟩
  obtain ⟨S,hS,hq,hd⟩ := h hT hl
  let q : ↥S → ℕ := Subtype.val
  have hp (j : ↥S) : (q j).Prime := (hS j j.property).1
  have hm (j : ↥S) : 2 * (∑ i, k i) ^ 2 ≤ q j :=
    le_trans (Nat.le_succ _) (hS j j.property).2.le
  have hpair : Pairwise fun i j => (q i).Coprime (q j) :=
    fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (Subtype.val_injective.ne hij)
  have hprod : ∏ j, q j = ∏ p ∈ S, p := by simpa [q] using Finset.prod_attach S id
  have hR' (i j l) : ((∏ j, q j : ℕ) : ℝ) ≤ R i j l := by
    rw [hprod]
    exact hq.trans (hR i j l)
  have hu := tuple_box_sieve q hp hm hpair s R hR' hs ha
  rw [Fintype.card_coe] at hu
  have hR0 (i j l) : 0 ≤ R i j l := le_trans (by positivity) (hR i j l)
  have hn : 0 ≤ ∏ i, ∏ j, ∏ l, R i j l :=
    prod_nonneg fun i _ => prod_nonneg fun j _ => prod_nonneg fun l _ => hR0 i j l
  exact hu.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) hn)
    (by positivity))

end Matrices

