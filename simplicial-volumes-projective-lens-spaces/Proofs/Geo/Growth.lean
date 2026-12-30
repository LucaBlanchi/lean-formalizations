module

public import Proofs.Geo.LogUpper

/-! Absolute constants in dimension three and the eventual strict gap at every prime. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma sv_unbounded (p k : ℕ) [Fact p.Prime] (t : ℝ) :
    ∃ b : ℕ, ∀ a : ℕ, b+1 ≤ a → t < sv (ZMod (p^(b+1))) (p^a) (k+1) := by
  obtain ⟨b,hb⟩ := exists_nat_gt t
  refine ⟨b,fun a q => ?_⟩
  have ha : 0 < a := by omega
  have d := sv_lower (p:=p) ha (Nat.succ_pos b) (dvd_refl _) k
  rw [min_eq_right q] at d
  refine hb.trans_le (le_trans ?_ d)
  have f : (b:ℝ) ≤ (↑(b+1:ℕ) : ℝ)*Real.logb 2 p - 1 := by
    have := mul_le_mul_of_nonneg_left (log_prime p) (Nat.cast_nonneg (α:=ℝ) (b+1))
    push_cast at *
    linarith
  exact (f.trans (le_max_right _ _)).trans (le_mul_of_one_le_left
    (by exact le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _)) (one_le_pow₀ (by norm_num)))

lemma strict_gap (p k : ℕ) [Fact p.Prime] :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ a : ℕ, N ≤ a →
      (sv (ZMod p) (p^a) (k+1) : ℝ) + η ≤ nv ℤ_[p] (p^a) (k+1) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨b,t⟩ := sv_unbounded p k (pairings (k+1+1) * (1 + 2 * Real.logb 2 p)^(k+1))
  refine ⟨((p:ℝ)^b)⁻¹,by positivity,b+1,fun a u => ?_⟩
  have q := (sv_one p a (k+1) (by omega)).trans_lt (t a u)
  have e : sv (ZMod p) (p^a) (k+1) < sv (ZMod (p^(b+1))) (p^a) (k+1) := by exact_mod_cast q
  have f : (sv (ZMod p) (p^a) (k+1) : ℝ) + 1 ≤ sv (ZMod (p^(b+1))) (p^a) (k+1) := by
    exact_mod_cast Nat.succ_le_of_lt e
  apply le_trans _ (reduction_volume p b (p^a) (k+1))
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (by linarith))

lemma sv_growth (p a b k : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    let D := min a b * Real.logb 2 p
    2^k * max 2 (D-1) ≤ (sv (ZMod (p^b)) (p^a) (k+1) : ℝ) ∧
    (sv (ZMod (p^b)) (p^a) (k+1) : ℝ) ≤ constant (k+1)*D^(k+1) :=
  ⟨sv_lower ha hb (dvd_refl _) _,sv_upper _ _ _ _ ha hb⟩

lemma nv_growth (p a k : ℕ) [Fact p.Prime] (ha : 0 < a) :
    2^k * max 2 (Real.logb 2 p - 1) ≤ nv ℤ_[p] (p^a) (k+1) ∧
    nv ℤ_[p] (p^a) (k+1) ≤ constant (k+1)*Real.logb 2 p^(k+1) :=
  ⟨nv_lower (dvd_pow_self _ ha.ne') _,nv_upper _ _ _ ha⟩

lemma three_growth (p a b : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    let D := min a b * Real.logb 2 p
    D / 2 ≤ (sv (ZMod (p^b)) (p^a) 1 : ℝ) ∧
    (sv (ZMod (p^b)) (p^a) 1 : ℝ) ≤ 15*D ∧
    Real.logb 2 p / 2 ≤ nv ℤ_[p] (p^a) 1 ∧ nv ℤ_[p] (p^a) 1 ≤ 15 * Real.logb 2 p := by
  have f := sv_growth p a b 0 ha hb
  have g := nv_growth p a 0 ha
  have t : constant 1 = 15 := by norm_num [constant,pairings]
  simp only [zero_add,pow_zero,one_mul,pow_one,t,max_le_iff] at f g
  exact ⟨by linarith [f.1.1,f.1.2],f.2,by linarith [g.1.1,g.1.2],g.2⟩

end CyclicBar.Geo
