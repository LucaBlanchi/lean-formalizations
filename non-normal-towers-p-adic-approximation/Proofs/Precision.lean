module

public import Proofs.Lift

@[expose] public noncomputable section

namespace NonNormalTower

variable {p : ℕ} [hp : Fact p.Prime] {n t : ℕ}

/-- The primary unit at p=2 is 81, the secondary one is 49.
For odd p only the primary unit is used. -/
lemma principal (p : ℕ) [Fact p.Prime] (b : Bool) (k : ℕ) :
    unitPart p b k ≡ 1 [MOD p] := by
  have hd : 1 ≤ depth p-loss p := by unfold depth loss; split <;> omega
  have he := (unit_residue p b k).of_dvd (show p ∣ p^(depth p-loss p) by
    simpa using pow_dvd_pow p hd)
  apply he.trans
  by_cases h : p = 2
  · subst p; cases b <;> decide
  · rw [seed, ite_eq_right h]
    exact Nat.add_modEq_left_iff.mpr (dvd_refl _)

lemma root_form (h : t ≡ 1 [MOD p^n]) (hn : 0 < n) :
    ∃ u, t = 1 + p^n*u := by
  have hpos : 1 ≤ t := by
    by_contra ht
    have hz : t = 0 := by omega
    rw [hz] at h
    have he := Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp h.symm)
    exact (one_lt_pow₀ hp.out.one_lt hn.ne').ne' he
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hpos).mp h.symm
  exact ⟨u, by omega⟩

omit hp in
lemma linearize (hn : 0 < n) (u j : ℕ) :
    (1+p^n*u)^j ≡ 1+p^n*(u*j) [MOD p^(n+1)] := by
  obtain ⟨r, hr⟩ := binomial j (p^n*u)
  rw [hr, show j * (p^n*u) = p^n*(u*j) by ring, add_assoc]
  apply Nat.add_modEq_left_iff.mpr
  have hd : p^(n+1) ∣ (p^n*u)^2 := by
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
  apply dvd_add
  · exact dvd_mul_of_dvd_right hd _
  · exact dvd_mul_of_dvd_left (hd.trans (pow_dvd_pow _ (by decide))) _

lemma principal_exponent (h : t ≡ 1 [MOD p]) (i : ℕ) :
    t^(p^i) ≡ 1 [MOD p^(i+1)] := by
  induction i with
  | zero => simpa
  | succ i ih =>
    obtain ⟨u, hu⟩ := root_form ih (Nat.succ_pos _)
    rw [pow_succ p i, pow_mul, hu]
    apply (linearize (p := p) (Nat.succ_pos i) u p).trans
    apply Nat.add_modEq_left_iff.mpr
    rw [pow_succ p (i+1), mul_comm u, ← mul_assoc]
    exact dvd_mul_right _ _

lemma boost (h : t ≡ 1+p^n [MOD p^(n+1)]) (hn : loss p < n) :
    t^p ≡ 1+p^(n+1) [MOD p^(n+2)] := by
  have h0 : t ≡ 1 [MOD p^n] :=
    (h.of_dvd (pow_dvd_pow _ n.le_succ)).trans (Nat.add_modEq_left_iff.mpr (dvd_refl _))
  obtain ⟨u, rfl⟩ := root_form h0 (by omega)
  have he := Nat.ModEq.add_left_cancel' _ h
  rw [pow_succ p n] at he
  have hu : u ≡ 1 [MOD p] := Nat.ModEq.mul_left_cancel' (pow_pos hp.out.pos n).ne'
    (by simpa only [mul_one] using he)
  obtain ⟨v,hv,he'⟩ := lift_one n u hn
  have hv' : v ≡ 1 [MOD p] := ((he'.of_dvd (by
    simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ n - loss p by omega)))).trans hu)
  rw [hv, pow_succ p (n+1)]
  exact (hv'.mul_left' (p^(n+1)) |>.add_left 1).trans (by rw [mul_one])

lemma boost_to {d : ℕ} (h : t ≡ 1+p^d [MOD p^(d+1)]) (hd : loss p < d)
    (hn : d ≤ n) : ∃ j, t^j ≡ 1+p^n [MOD p^(n+1)] := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by rwa [pow_one]⟩
  | succ n hn ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j*p, by rw [pow_mul]; exact boost hj (hd.trans_le hn)⟩

lemma primary (p : ℕ) [Fact p.Prime] (k : ℕ) {n : ℕ} (hn : loss p < n) :
    ∃ j, unitPart p false k ^ j ≡ 1+p^n [MOD p^(n+1)] := by
  apply boost_to (d := loss p+1) _ (Nat.lt_succ_self _) hn
  have he := unit_residue p false k
  by_cases h : p = 2
  · subst p; exact he
  · simp [depth, loss, seed, h] at he ⊢
    exact he

lemma secondary (k : ℕ) :
    unitPart 2 true k ≡ 1+2^1 [MOD 2^(1+1)] :=
  (unit_residue 2 true k).of_dvd (by decide)

end NonNormalTower
