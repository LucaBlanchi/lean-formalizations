module

public import Proofs.Divide

@[expose] public section
open Matrix
namespace BoundaryMinors

def D (P J n : ℕ) : ℤ := (P : ℤ)^n - (J : ℤ)^n

variable {F I : Type*} [Fintype F] [Fintype I] [DecidableEq F] {p P J k : ℕ}

theorem ascending (l : J < P) (h : 2 ≤ P) : StrictMono (D P J) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have pos : 1 ≤ (P : ℤ)^n := one_le_pow₀ (by omega)
  have hc : (J : ℤ)^n ≤ (P : ℤ)^n := pow_le_pow_left₀ (by omega) (by omega) _
  unfold D
  rw [pow_succ,pow_succ]
  by_cases e : J = 0
  · have d : 0 ≤ (J:ℤ)^n := by positivity
    have := mul_le_mul_of_nonneg_left (show 2 ≤ (P:ℤ) by omega)
      (show 0 ≤ (P:ℤ)^n by omega)
    rw [e,Nat.cast_zero,mul_zero]
    rw [e,Nat.cast_zero] at d
    linarith
  · have m := mul_le_mul_of_nonneg_left (show (J:ℤ)+1 ≤ P by omega)
      (show 0 ≤ (P:ℤ)^n by omega)
    have t := mul_le_mul_of_nonneg_right hc (show 0 ≤ (J:ℤ)-1 by omega)
    linarith

theorem size_lower (l : J < P) (h : 2 ≤ P) (n : ℕ) : (n : ℤ) ≤ D P J n := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    have : D P J n < D P J (n+1) := ascending l h (Nat.lt_succ_self n)
    omega

/-- At sufficiently high precision, divisibility of the boundary forces an
integral lift with the same coordinate residues modulo the prime. -/
theorem lift (hp : p.Prime) (l : J < P) (h : 2 ≤ P)
    (B : Matrix I F ℤ) (e : Boundary P J B)
    (large : D P J (Fintype.card I) < (p:ℤ)^k)
    (x : I → ℤ) (hx : ∀ i, (p:ℤ)^k ∣ (x ᵥ* B) i) :
    ∃ y : I → ℤ, y ᵥ* B = 0 ∧ ∀ i, (p:ℤ) ∣ y i - x i := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI => exact ⟨0,by simp,fun i => isEmptyElim i⟩
  | inr hI =>
    obtain ⟨n,s,c,g,d,b,mx⟩ := maximal l B e
    by_cases hn : n = 0
    · exact ⟨x,recover B s c g d mx x (by subst n; ext i; exact Fin.elim0 i),by simp⟩
    have bd : |(minor B s c).det| < (p:ℤ)^k :=
      (compressed_bound (by omega) l.le B e s c g).trans_lt
        (((ascending l h).monotone b).trans_lt large)
    have nd : ¬ (p:ℤ)^k ∣ (minor B s c).det := by
      intro div
      have v : (p:ℤ)^k ∣ |(minor B s c).det| := by
        rcases le_total 0 (minor B s c).det with r|r
        · rwa [abs_of_nonneg r]
        · rw [abs_of_nonpos r]; exact dvd_neg.mpr div
      have := Int.le_of_dvd (abs_pos.mpr d) v
      omega
    obtain ⟨y,z,hy,rfl⟩ := projection B s c x ((p:ℤ)^k) hx
    exact clear hp B x z k _ nd (recover B s c g d mx _ hy)

end BoundaryMinors
