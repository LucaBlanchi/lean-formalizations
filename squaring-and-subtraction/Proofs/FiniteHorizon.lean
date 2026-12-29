module

public import Proofs.StableScale
public import Proofs.Horizon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First minimizing steps for an arbitrary fixed finite horizon. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {p : Polynomial ℤ} {B n J : ℕ}


open Filter Polynomial

theorem cost_mono (hn : 1<n) (j : ℕ) :
    stableLength n + j ≤ length (n^(2^j)) := by
  have := stable_upper n j
  have := power_size (show tower 0 ≤ n from hn) j;omega

theorem scale_lower (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∀ᶠ t : ℕ in atTop, 1 < input p t ∧ t≤stableLength (input p t) := by
  filter_upwards [poly_bounds hp hd,stable_close (by decide : 1<2) 0,eventually_ge_atTop 5]
    with t hb hc ht
  have h := (Nat.le_self_pow hd.ne' _).trans hb.2.1
  have h₀ : t ≤ tower t := tower_strict.id_le t
  refine ⟨by omega,?_⟩
  rcases lt_or_ge (input p t) (tower t) with e|e
  · have := hc _ h e;omega
  exact stable_bound e

theorem fixed_cost (hp : p.Monic) (hd : 0<p.natDegree) (j : ℕ)
    (h : PositiveCoeffs (p^(2^j))) :
    ∃ B : ℕ, ∀ᶠ t : ℕ in atTop, length ((input p t)^(2^j))=t+B+j := by
  obtain ⟨b,hb⟩ := poly_permanent (hp.pow _) (by rw [natDegree_pow];positivity) h
  refine ⟨b-j,?_⟩
  filter_upwards [hb,powers_input hp hd,scale_lower hp hd] with t hb he ht
  rw [he] at hb
  have := cost_mono ht.1 j
  have := ht.2;omega

theorem polynomial_horizon (hp : p.Monic) (hd : 0<p.natDegree)
    (h : PositiveCoeffs (p^(2^J))) :
    ∃ (B j : ℕ), j≤J ∧ PositiveCoeffs (p^(2^j)) ∧ ∀ᶠ t : ℕ in atTop,
      length ((input p t)^(2^J))=t+B+J ∧ length ((input p t)^(2^j))=t+B+j ∧
      ∀ k<j, t+B+k<length ((input p t)^(2^k)) := by
  obtain ⟨B,hB⟩ := fixed_cost hp hd J h
  let M (k : ℕ) := ∃ᶠ t : ℕ in atTop, length ((input p t)^(2^k)) ≤ t+B+k
  have hm : M J := (hB.mono fun _ h => h.le).frequently
  have hm' : ∃ k,M k := ⟨J,hm⟩
  let j := Nat.find hm'
  have hj : j≤J := Nat.find_min' hm' hm
  have hj' : M j := Nat.find_spec hm'
  have h' : ∃ᶠ t : ℕ in atTop, length (input (p^(2^j)) t) ≤ t+(B+j) := by
    refine (hj'.and_eventually (powers_input hp hd)).mono ?_
    rintro t ⟨h₁,h₂⟩;rw [h₂,←Nat.add_assoc];exact h₁
  obtain ⟨hc,he⟩ := pump (hp.pow _) (by rw [natDegree_pow];positivity) (B+j) h'
  have old (k : ℕ) (hk : k≤j) : ∀ᶠ t : ℕ in atTop, ∀ l<k,t+B+l<length ((input p t)^(2^l)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hn : ¬ M k := Nat.find_min hm' (show k<j from hk)
      filter_upwards [ih (by omega),not_frequently.mp hn] with t ht hu l hl
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h|rfl
      · exact ht _ h
      exact lt_of_not_ge hu
  refine ⟨B,j,hj,hc,?_⟩
  filter_upwards [hB,he,old j le_rfl,powers_input hp hd,scale_lower hp hd] with t ht hu hv hw hx
  rw [hw] at hu
  have ht' := ((minimal (show 0<(input p t)^(2^j) from pow_pos (by have := hx.1;omega) _)).squares (J-j)).le
  rw [←pow_mul,←pow_add,Nat.add_sub_of_le hj] at ht'
  exact ⟨ht,by omega,hv⟩

theorem eventual_positive (hp : p.Monic) (hd : 0<p.natDegree)
    (h : PositiveCoeffs (p^(2^J))) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ,stableLength (input p t)+k = length ((input p t)^(2^k)) →
      PositiveCoeffs (p^(2^k)) := by
  obtain ⟨B,j,hj,hc,hB⟩ := polynomial_horizon hp hd h
  filter_upwards [hB,scale_lower hp hd] with t ht ht' k hk
  have hkj : j ≤ k := by
    by_contra! hno
    have := ht.2.2 k hno
    have := cost_mono ht'.1 J
    have := ht.1;omega
  clear hk
  induction k,hkj using Nat.le_induction with
  | base => exact hc
  | succ k _ ih =>
    rw [pow_succ 2,pow_mul,sq]
    exact ih.mul ih

end AMC.Simulation
