module

public import Proofs.Generate

@[expose] public noncomputable section

namespace NonNormalTower

def lifts (p m r : ℕ) := p*(m-r)+r

def component (p : ℕ) (b : Bool) (k m r : ℕ) :=
  unitPart p b k ^ (p*(m-r)) * unitPart p b (k+1)^r

variable {p n m r a : ℕ} [hp : Fact p.Prime]

lemma positive_choice (p n m a : ℕ) [hp : Fact p.Prime] (hm : p^n < m) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ p^n ∧ lifts p m r ≡ a [MOD p^n] := by
  have hc : Nat.Coprime (p-1) (p^n) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [hp.out.coprime_iff_not_dvd]
    intro h
    have := hp.out.one_lt
    have := Nat.le_of_dvd (by omega : 0 < p-1) h
    omega
  let U := ZMod.unitOfCoprime (p-1) hc
  let x : ZMod (p^n) := ↑U⁻¹ * (p*m-a) - 1
  let r := x.val + 1
  have hr : r ≤ p^n := ZMod.val_lt x
  have hmr := hr.trans hm.le
  have he : (r : ZMod (p^n)) = ↑U⁻¹ * (p*m-a) := by
    rw [show r = x.val+1 from rfl, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    exact sub_add_cancel _ _
  refine ⟨r, Nat.succ_pos _, hr, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, lifts, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hmr]
  have hU : (p : ZMod (p^n)) - 1 = U := by
    rw [show U = _ from rfl, ZMod.coe_unitOfCoprime, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  rw [show (p : ZMod (p^n)) * (m-r) + r = p*m - (p-1)*r by ring, hU, he,
      ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel]

lemma power_adjust {u b : ℕ} (hu : u ≡ 1 [MOD p]) (he : a ≡ b [MOD p^n]) :
    u^a ≡ u^b [MOD p^n] := by
  have h := (principal_exponent hu n).of_dvd (pow_dvd_pow p n.le_succ)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at h
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
  exact pow_eq_pow_of_modEq he h

lemma adjust (b : Bool) {k : ℕ} (hk : n ≤ k) (he : lifts p m r ≡ a [MOD p^n]) :
    component p b k m r ≡ unitPart p b k^a [MOD p^n] := by
  apply Nat.ModEq.trans _ (power_adjust (principal p b k) he)
  rw [component, lifts, pow_add]
  have h : n ≤ depth p + k - loss p := by unfold depth loss; split <;> omega
  exact Nat.ModEq.mul_left _ (((unit_step p b k).of_dvd (pow_dvd_pow p h)).pow r)

/-- At odd p the secondary slots are padding, ignored in the formula. -/
structure Stage where
  torus : ℕ
  counts : Bool → ℕ
  levels : Bool → ℕ

structure Cut where
  torus : ℕ
  counts : Bool → ℕ

def Deep (p n : ℕ) (s : Stage) :=
  p^n < s.torus ∧ ∀ b, p^n < s.counts b ∧ n ≤ s.levels b

def Small (p n : ℕ) (r : Cut) :=
  (1 ≤ r.torus ∧ r.torus ≤ p^n) ∧ ∀ b, 1 ≤ r.counts b ∧ r.counts b ≤ p^n

def betti (p : ℕ) (s : Stage) (r : Cut) := lifts p s.torus r.torus

def torsion (p : ℕ) (s : Stage) (r : Cut) :=
  combine p (component p false (s.levels false) (s.counts false) (r.counts false))
    (component p true (s.levels true) (s.counts true) (r.counts true))

lemma combine_mod {q a b c d : ℕ} (ha : a ≡ b [MOD q]) (hc : c ≡ d [MOD q]) (p : ℕ) :
    combine p a c ≡ combine p b d [MOD q] := by
  unfold combine
  split
  · exact ha.mul hc
  · simpa

theorem finite_choice (s : Stage) (hs : Deep p n s) (x y : ℕ) (hy : y ≡ 1 [MOD p]) :
    ∃ r : Cut, Small p n r ∧ betti p s r ≡ x [MOD p^n] ∧ torsion p s r ≡ y [MOD p^n] := by
  obtain ⟨a,b,h⟩ := generate p (s.levels false) (s.levels true) hy n
  obtain ⟨r,hr,hr',he⟩ := positive_choice p n s.torus x hs.1
  obtain ⟨j,hj,hj',hj''⟩ := positive_choice p n (s.counts false) a (hs.2 false).1
  obtain ⟨k,hk,hk',hk''⟩ := positive_choice p n (s.counts true) b (hs.2 true).1
  refine ⟨⟨r, fun t => if t then k else j⟩, ⟨⟨hr,hr'⟩, ?_⟩, he, ?_⟩
  · rintro (_|_)
    · exact ⟨hj,hj'⟩
    · exact ⟨hk,hk'⟩
  · exact (combine_mod (adjust false (hs.2 false).2 hj'')
      (adjust true (hs.2 true).2 hk'') p).trans h

lemma component_principal (p : ℕ) [Fact p.Prime] (b : Bool) (k m r : ℕ) :
    component p b k m r ≡ 1 [MOD p] := by
  simpa only [component, one_pow, one_mul] using
    ((principal p b k).pow (p*(m-r))).mul ((principal p b (k+1)).pow r)

lemma torsion_principal (p : ℕ) [Fact p.Prime] (s : Stage) (r : Cut) :
    torsion p s r ≡ 1 [MOD p] :=
  combine_principal (component_principal p false _ _ _) (component_principal p true _ _ _)

end NonNormalTower
