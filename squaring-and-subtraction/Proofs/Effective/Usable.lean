module

public import Proofs.Effective.Payment
public import Proofs.Recover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform evaluation of one more tower variable. -/
@[expose] public noncomputable section
namespace AMC.Effective
open Finset Polynomial Simulation

abbrev Own (S : Set ℤ) (x : ℤ) := Formula S x 1 1

def Usable (S : Set ℤ) (T : Set ℕ) (k b : ℕ) :=
  ∀ x : ℤ, Formula S x (2^k) (tower k) → Pay T x.natAbs b

def base (M k : ℕ) := M^(2^(k+2))

variable {S : Set ℤ} {T U : Set ℕ} {k b n M V : ℕ} {x : ℤ}

lemma Own.keep (h : Own S x) (y : ℤ) : Own (insert y S) x := by
  simpa using h.subst (D:=1) (B:=1) (by decide)
    (fun z hz => Formula.var (show z ∈ insert y S from .inr hz))

lemma Own.abs (h : Own S x) : Own S (x.natAbs:ℤ) := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e];exact h
  rw [abs_of_nonpos e];exact h.neg

lemma Usable.extend (h : Usable S T k b) (l : T ⊆ U) : Usable S U k b :=
  fun _ e => (h _ e).extend l

lemma Usable.more (h : Usable S T k b) (l : b ≤ n) : Usable S T k n :=
  fun _ e => (h _ e).more l

lemma Usable.toNat (h : Usable S T k b) (hz : 0 ∈ T)
    (hx : Formula S x (2^k) (tower k)) : Pay T x.toNat b := by
  by_cases e : 0 ≤ x
  · rw [show x.toNat = x.natAbs by omega];exact h _ hx
  rw [show x.toNat = 0 by omega];exact (Pay.old hz).more (Nat.zero_le _)

lemma Usable.adjoin (h : Usable S T (4*k) b) (hk : 2 ≤ k)
    (v : Formula S x (2^(k+2)) 2) : Usable (insert x S) T k b := by
  intro z hz
  have sm (y : ℤ) (hy : y ∈ insert x S) : Formula S y (2^(k+2)) 2 := by
    rcases hy with rfl|e
    · exact v
    exact (Formula.var e).weaken (Nat.one_le_pow _ _ (by decide)) (by decide)
  apply h
  apply (hz.subst (by decide) sm).weaken
  · rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  change tower k * tower k ≤ tower (4*k)
  rw [←sq,show tower k^2 = tower (k+1) by rw [tower_add];rfl]
  exact tower_mono (by omega)

lemma peak_power (h : Own S (M:ℤ)) (k : ℕ) :
    Formula S (base M k:ℤ) (2^(k+2)) 1 := by
  simpa [base] using h.pow (2^(k+2))

lemma weight_extra (hk : 2 ≤ k) : tower k+2 ≤ tower (4*k) := by
  have p := tower_big k
  have := tower_mono (by omega : k+1 ≤ 4*k)
  rw [tower_add] at this
  change tower k ^ 2 ≤ _ at this
  nlinarith

lemma Usable.digit (h : Usable S T (4*k) b) (hz : 0 ∈ T) (hk : 2 ≤ k)
    (hm : 2 ≤ M) (bound : ∀ z ∈ S, Int.natAbs z ≤ M)
    (own : Own S (M:ℤ)) (a : Formula S x (2^k) (tower k)) : Digit T (base M k) b x := by
  have big : x.natAbs < base M k := by
    have le := a.bound (by omega : 0 < M) bound
    have w : tower k ≤ M^(2^k) := Nat.pow_le_pow_left hm _
    have c := le.trans (Nat.mul_le_mul_right _ w)
    rw [←pow_add,←two_mul,←pow_succ'] at c
    exact c.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by decide) (by omega)))
  have deg : 2^(k+2) ≤ 2^(4*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have d : 2^k ≤ 2^(4*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have z := weight_extra hk
  intro e he
  refine ⟨by omega,by omega,h.toNat hz ?_,h.toNat hz ?_⟩
  · exact (a.sub (.num (e:ℤ))).weaken (max_le d (Nat.zero_le _)) (by simp;omega)
  exact ((peak_power own k).add (a.sub (.num (e:ℤ)))).weaken (max_le deg (max_le d (Nat.zero_le _))) (by simp;omega)

lemma Usable.tall (h : Usable S T (4*k) b) (hz : 0 ∈ T) (hk : 2 ≤ k)
    (hm : 2 ≤ M) (bound : ∀ z ∈ S, Int.natAbs z ≤ M) (own : Own S (M:ℤ))
    (big : base M k ≤ n) (hn : n ∈ T) (hg : n-base M k ∈ T) :
    Usable (insert (n:ℤ) S) T k ((2^k+1)*(b+3)) := by
  intro z hz'
  have mod : Formula (insert (n:ℤ) S) (z.natAbs:ℤ) (2^k) (tower k) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 z with e|e
    · rw [abs_of_nonneg e];exact hz'
    rw [abs_of_nonpos e];exact hz'.neg
  obtain ⟨p,q,e,d,s,l⟩ := mod.split
  have c (i : ℕ) : q.coeff i ≤ tower k := by
    by_cases le : i ≤ q.natDegree
    · rw [eval_eq_sum_range] at s
      simp only [one_pow,mul_one] at s
      exact (single_le_sum (f:=q.coeff) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega))).trans s
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _
  have g (i : ℕ) := h.digit hz hk hm bound own ((l i).weaken le_rfl (c i))
  have z' := horner d (by unfold base;positivity) big hn hg g 0 (Nat.zero_le _)
    (by rw [e];simp)
  simpa only [e,Nat.cast_zero,sub_zero,Int.toNat_natCast] using z'

end AMC.Effective
