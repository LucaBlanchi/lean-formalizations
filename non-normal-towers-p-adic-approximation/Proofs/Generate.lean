module

public import Proofs.Precision

@[expose] public noncomputable section

namespace NonNormalTower

variable {p : ℕ} [hp : Fact p.Prime] {n t x : ℕ}

lemma residue_digit (he : x ≡ t [MOD p^n]) :
    ∃ d : ℕ, x + p^n*d ≡ t [MOD p^(n+1)] := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp he
  refine ⟨(z%(p:ℤ)).toNat, Nat.modEq_iff_dvd.mpr ?_⟩
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne'),
      ← sub_sub, hz, ← mul_sub, pow_succ, Int.natCast_mul]
  exact mul_dvd_mul_left _ ⟨z / (p:ℤ), by have := Int.emod_add_mul_ediv z (p:ℤ); omega⟩

lemma advance (hn : 0 < n) (hx : x ≡ 1 [MOD p]) (he : x ≡ t [MOD p^n])
    {a : ℕ} (ha : a ≡ 1+p^n [MOD p^(n+1)]) :
    ∃ d : ℕ, x * a^d ≡ t [MOD p^(n+1)] := by
  obtain ⟨d,hd⟩ := residue_digit he
  have hh : a^d ≡ 1+p^n*d [MOD p^(n+1)] := by
    apply (ha.pow d).trans
    simpa only [mul_one, one_mul] using linearize (p:=p) hn 1 d
  refine ⟨d, (hh.mul_left x).trans ?_⟩
  rw [mul_add, mul_one, mul_left_comm]
  apply Nat.ModEq.trans _ hd
  rw [pow_succ]
  apply Nat.ModEq.add_left
  exact Nat.ModEq.mul_left' _ (by simpa only [one_mul] using hx.mul_right d)

def combine (p a b : ℕ) := a * (if p = 2 then b else 1)

lemma combine_mul (p x y a b : ℕ) :
    combine p x y * combine p a b = combine p (x*a) (y*b) := by
  unfold combine
  split <;> ring

omit hp in
lemma combine_principal {a b : ℕ} (hx : a ≡ 1 [MOD p]) (hy : b ≡ 1 [MOD p]) :
    combine p a b ≡ 1 [MOD p] := by
  unfold combine
  split
  · simpa only [one_mul] using hx.mul hy
  · rwa [mul_one]

/-- At every digit position one of the two generators has a power congruent
to 1+p^n modulo p^(n+1). Only the first position at p=2 uses 49. -/
lemma generator (k l : ℕ) (hn : 0 < n) :
    ∃ j d : ℕ, combine p (unitPart p false k ^ j) (unitPart p true l ^ d)
      ≡ 1+p^n [MOD p^(n+1)] := by
  by_cases hh : loss p < n
  · obtain ⟨j,hj⟩ := primary p k hh
    exact ⟨j, 0, by simpa [combine] using hj⟩
  · have he : p = 2 := by by_contra he; simp [loss,he,hn] at hh
    subst p
    have h : n = 1 := by simp [loss] at hh; omega
    subst n
    exact ⟨0, 1, by simpa [combine] using secondary l⟩

theorem generate (p : ℕ) [Fact p.Prime] (k l : ℕ) (ht : t ≡ 1 [MOD p]) (n : ℕ) :
    ∃ a b : ℕ, combine p (unitPart p false k ^ a) (unitPart p true l ^ b) ≡ t [MOD p^n] := by
  induction n with
  | zero => exact ⟨0, 0, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, 0, by simpa [combine] using ht.symm⟩
    obtain ⟨a,b,he⟩ := ih
    obtain ⟨j,r,hj⟩ := generator (p := p) k l (Nat.pos_of_ne_zero hn)
    have h₀ : unitPart p false k ^ a ≡ 1 [MOD p] := by
      simpa only [one_pow] using (principal p false k).pow a
    have h₁ : unitPart p true l ^ b ≡ 1 [MOD p] := by
      simpa only [one_pow] using (principal p true l).pow b
    obtain ⟨d,hd⟩ := advance (Nat.pos_of_ne_zero hn) (combine_principal h₀ h₁) he hj
    refine ⟨a+j*d, b+r*d, ?_⟩
    rw [pow_add _ a, pow_add _ b, pow_mul, pow_mul, ← combine_mul]
    convert hd using 2
    unfold combine
    split <;> simp [mul_pow]

end NonNormalTower
