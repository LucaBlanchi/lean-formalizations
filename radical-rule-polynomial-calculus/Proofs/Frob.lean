module
public import Proofs.Calculus

@[expose] public section
noncomputable section
namespace RadicalPC
open MvPolynomial
variable {σ K : Type} [Field K] {F : Set (MvPolynomial σ K)}
variable {r : Bool} {D : ℕ} {P Q : MvPolynomial σ K}

theorem bool_degree (i : σ) (k : ℕ) (hk : 0 < k) :
    ((X i : MvPolynomial σ K)^k - X i).totalDegree ≤ k := by
  apply (totalDegree_sub ..).trans
  rw [totalDegree_X_pow,totalDegree_X]
  exact max_le le_rfl hk

theorem bool_pow (hf : Boolean F) (i : σ) (k : ℕ) (hk : 0 < k) (hd : k ≤ D) :
    Derives F false D (X i^k-X i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · simp [h]; exact .zero
    have e := (ih (by omega) (by omega)).var i ((totalDegree_mul ..).trans
      ((Nat.add_le_add (bool_degree i k (by omega)) (totalDegree_X _).le).trans hd))
    have b : Derives F false D (X i^2-X i) :=
      .input (hf i) ((bool_degree i 2 (by decide)).trans (by omega))
    convert e.add b using 1
    ring

variable (p : ℕ) [Fact p.Prime] [CharP K p]

def twist (P : MvPolynomial σ K) := MvPolynomial.map (frobenius K p) P

theorem twist_degree (P : MvPolynomial σ K) :
    (twist p P).totalDegree ≤ P.totalDegree := degree_le (support_map_subset _ _)

theorem frob_relation (hf : Boolean F) (P : MvPolynomial σ K)
    (hd : p * P.totalDegree ≤ D) : Derives F false D (P^p-twist p P) := by
  have hp := (Fact.out : p.Prime).pos
  induction P using MvPolynomial.induction_on'' with
  | C a =>
    simp [twist,frobenius_def]
    exact .zero
  | monomial_add a b f ha hb ih im =>
    obtain ⟨hl,hr⟩ := max_le_iff.mp (split_degree ha hb)
    have h := (im ((Nat.mul_le_mul_left p hl).trans hd)).add (ih ((Nat.mul_le_mul_left p hr).trans hd))
    convert h using 1
    unfold twist
    rw [add_pow_char,map_add]
    ring
  | mul_X f i ih =>
    by_cases h : f = 0
    · simp [h,twist,zero_pow hp.ne']; exact .zero
    rw [totalDegree_mul_of_isDomain h (X_ne_zero _),totalDegree_X,Nat.mul_add,Nat.mul_one] at hd
    have t := twist_degree p f
    have dp := totalDegree_pow f p
    have dr := totalDegree_sub (f^p) (twist p f)
    have df := Nat.le_mul_of_pos_left f.totalDegree hp
    have e := (ih (by omega)).times (X i ^ p) (by rw [totalDegree_X_pow]; omega)
    have b := (bool_pow (D := D) hf i p hp (by omega)).times (twist p f)
      ((Nat.add_le_add (bool_degree i p hp) t).trans (by omega))
    convert e.add b using 1
    unfold twist
    rw [mul_pow,map_mul,map_X]
    ring

end RadicalPC
