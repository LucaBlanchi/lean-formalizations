module

public import Proofs.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Any prescribed step can be the first bounded offset in a polynomial family. -/
@[expose] public section
namespace AMC
open Filter Set Topology Polynomial

variable {p : ℤ[X]} {n j k : ℕ}

theorem powers_input (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ, input (p^k) t = (input p t)^k := by
  filter_upwards [poly_bounds hp hd] with t ht k
  unfold input
  conv_lhs => rw [eval_pow,← Int.toNat_of_nonneg ht.1.le,← Nat.cast_pow,Int.toNat_natCast]

theorem prescribed_drop (J : ℕ) :
    ∃ p : ℤ[X], p.Monic ∧ 0 < p.natDegree ∧
      (∀ j ≤ J, ∀ B : ℕ, ∀ᶠ t : ℕ in atTop, t+B < length ((input p t)^(2^j))) ∧
      (∃ B : ℕ, ∀ᶠ t : ℕ in atTop, length ((input p t)^(2^(J+1))) = t+B) := by
  obtain ⟨p,hp,hd,h₁,h₂⟩ := positive_threshold J
  have d (k : ℕ) : 0 < (p^(2^k)).natDegree := by rw [natDegree_pow]; positivity
  refine ⟨p,hp,hd,?_,?_⟩
  · intro j hj B
    filter_upwards [poly_diverges (hp.pow _) (d j) (h₁ j hj) B,powers_input hp hd] with t ht he
    rwa [he] at ht
  obtain ⟨B,hB⟩ := poly_permanent (hp.pow _) (d (J+1)) h₂
  refine ⟨B,?_⟩
  filter_upwards [hB,powers_input hp hd] with t ht he
  rwa [he] at ht

theorem horizon_result (J g N : ℕ) :
    ∃ n > N, 1 < n ∧ length (n^(2^(J+1))) + g < length (n^(2^J)) ∧
      ∀ j ≤ J, stableLength n + j < length (n^(2^j)) := by
  obtain ⟨p,hp,hd,h₁,B,hB⟩ := prescribed_drop J
  obtain ⟨t,⟨ht,ht'⟩,ht'',ht'''⟩ := ((hB.and (h₁ J le_rfl (B+g))).and
    ((poly_bounds hp hd).and (eventually_ge_atTop (2*N+4)))).exists
  let n := input p t
  have hn : 2*N+4 ≤ 2*n :=
    (ht'''.trans (tower_strict.id_le t)).trans ((Nat.le_self_pow hd.ne' _).trans ht''.2.1)
  have he : length (n^(2^(J+1))) + g < length (n^(2^J)) := by
    unfold n
    rw [ht,add_assoc]
    exact ht'
  refine ⟨n,by omega,by omega,he,fun j hj => ?_⟩
  have low := stable_upper n (J+1)
  have pos := power_size (show tower 0 ≤ n by change 2 ≤ n; omega) (J+1)
  have h := ((minimal (show 0 < n^(2^j) from pow_pos (by omega) _)).squares (J-j)).le
  rw [← pow_mul,← pow_add,Nat.add_sub_of_le hj] at h
  omega

end AMC
