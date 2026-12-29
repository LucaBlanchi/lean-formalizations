module

public import Proofs.Taylor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace PadicBetti

open Classical MvPolynomial

/-- Integer truncation using a bounded choice of digits. -/
def trunc (p : ℕ) (A : ℕ → ℕ) (c : ℤ) (F : ℕ → Prop) : ℕ → ℤ
  | 0 => 0
  | n+1 => trunc p A c F n + if F n then c * (p : ℤ)^A n else 0

def Sparse (A : ℕ → ℕ) : Prop :=
  StrictMono A ∧ ∀ d : ℕ, ∃ N, ∀ n ≥ N, d * (A n + 1) < A (n+1)

namespace Lacunary

variable {p : ℕ} {A : ℕ → ℕ} {ι : Type}

theorem trunc_step (hp : 1 < p) (hA : StrictMono A) (c : ℤ) (F : ℕ → Prop) (n : ℕ) :
    |trunc p A c F (n+1)| ≤ 2 * |c| * (p : ℤ)^A n := by
  have hp' : (2 : ℤ) ≤ p := by omega
  have step (i : ℕ) :
      |trunc p A c F (i+1)| ≤ |trunc p A c F i| + |c| * (p : ℤ)^A i := by
    rw [trunc]
    refine (abs_add_le ..).trans ?_
    split
    · simp [abs_mul]
    · simp only [abs_zero, add_zero]; exact le_add_of_nonneg_right (by positivity)
  have bound (i : ℕ) : |trunc p A c F i| ≤ |c| * (p : ℤ)^A i := by
    induction i with
    | zero => rw [trunc,abs_zero]; positivity
    | succ i ih =>
      refine (step i).trans ?_
      calc
        _ ≤ |c| * (p : ℤ)^A i + |c| * (p : ℤ)^A i := add_le_add_left ih _
        _ = |c| * ((p : ℤ)^A i * 2) := by ring
        _ ≤ |c| * (p : ℤ)^(A i + 1) := by rw [pow_succ]; gcongr
        _ ≤ _ := by gcongr; omega; exact hA (Nat.lt_succ_self _)
  have h := step n
  linarith [bound n]

theorem abs_le_pow (hp : 1 < p) (c : ℤ) : |c| ≤ (p : ℤ)^c.natAbs := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Nat.lt_pow_self (n := c.natAbs) hp).le

theorem trunc_bound (hp : 1 < p) (hA : StrictMono A) (c : ℤ) (F : ℕ → Prop) (n : ℕ) :
    |trunc p A c F (n+1)| ≤ (p : ℤ)^((2*c.natAbs+2) * (A n+1)) := by
  have hp' : (2 : ℤ) ≤ p := by omega
  refine (trunc_step hp hA c F n).trans ?_
  calc
    _ ≤ (p : ℤ) * (p : ℤ)^c.natAbs * (p : ℤ)^A n := by gcongr; exact abs_le_pow hp c
    _ = (p : ℤ)^(c.natAbs+1+A n) := by rw [pow_add,pow_succ']
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega

theorem poly_bound (hp : 1 < p) (hA : StrictMono A) (c : ℤ) (F : ι → ℕ → Prop)
    (P : MvPolynomial ι ℤ) :
    ∃ d : ℕ, ∀ n : ℕ, |eval (fun i => trunc p A c (F i) (n+1)) P| ≤
      (p : ℤ)^(d * (A n+1)) := by
  have hp' : (2 : ℤ) ≤ p := by omega
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs,fun n => ?_⟩
    rw [eval_C]
    exact (abs_le_pow hp a).trans
      (pow_le_pow_right₀ (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
  | add P Q hp1 hp2 =>
    obtain ⟨d,h⟩ := hp1
    obtain ⟨e,g⟩ := hp2
    refine ⟨d+e+1, fun n => ?_⟩
    rw [map_add]
    refine (abs_add_le ..).trans ((add_le_add (h n) (g n)).trans ?_)
    let B := (d+e) * (A n+1)
    calc
      _ ≤ (p : ℤ)^B + (p : ℤ)^B := by
        apply add_le_add <;> apply pow_le_pow_right₀ (by omega) <;>
          exact Nat.mul_le_mul_right _ (by omega)
      _ = (p : ℤ)^B * 2 := by ring
      _ ≤ (p : ℤ)^(B+1) := by rw [pow_succ]; gcongr
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by omega)
        rw [Nat.add_mul, one_mul]
        unfold B
        omega
  | mul_X P i hp1 =>
    obtain ⟨d,h⟩ := hp1
    refine ⟨d+(2*c.natAbs+2), fun n => ?_⟩
    rw [map_mul, eval_X, abs_mul, Nat.add_mul, pow_add]
    exact mul_le_mul (h n) (trunc_bound hp hA c (F i) n) (abs_nonneg _) (by positivity)

theorem eventually_small (hp : 1 < p) (hA : Sparse A) (c : ℤ) (F : ι → ℕ → Prop)
    (P : MvPolynomial ι ℤ) :
    ∃ N, ∀ n ≥ N, |eval (fun i => trunc p A c (F i) n) P| < (p : ℤ)^A n := by
  obtain ⟨d,h⟩ := poly_bound hp hA.1 c F P
  obtain ⟨N,g⟩ := hA.2 d
  refine ⟨N+1, ?_⟩
  rintro (_|n) hn
  · omega
  exact (h n).trans_lt (pow_lt_pow_right₀ (by omega) (g n (by omega)))

end Lacunary
end PadicBetti
