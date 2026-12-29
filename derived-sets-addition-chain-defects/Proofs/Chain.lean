module

public import Proofs.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace AdditionDefects

variable {s : Bool} {a : ℕ → ℕ} {m n r i j k : ℕ}

theorem Chain.take (h : Chain s a r) (hi : i ≤ r) : Chain s a i :=
  ⟨h.1, fun l hl => h.2 l (lt_of_lt_of_le hl hi)⟩

theorem Chain.positive (h : Chain s a r) (hi : i ≤ r) : 0 < a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [h.1]
    | succ i =>
      obtain ⟨j, hj, k, hk, _, e⟩ := h.2 i hi
      rw [e]
      exact Nat.add_pos_left (ih j (by omega) (by omega)) _

theorem Chain.append (h : Chain s a r) (hj : j ≤ r) (hk : k ≤ r)
    (hs : s = true → j = r) :
    ∃ b, Chain s b (r + 1) ∧ (∀ l ≤ r, b l = a l) ∧ b (r + 1) = a j + a k := by
  let b := fun l => if l ≤ r then a l else a j + a k
  have eq : ∀ l ≤ r, b l = a l := fun l hl => by simp [b, hl]
  have last : b (r+1) = a j + a k := by simp [b]
  refine ⟨b, ⟨(eq 0 (Nat.zero_le _)).trans h.1, ?_⟩, eq, last⟩
  intro l hl
  by_cases e : l = r
  · subst l
    exact ⟨j, hj, k, hk, hs, by rw [last, eq j hj, eq k hk]⟩
  obtain ⟨u, hu, v, hv, hst, hvu⟩ := h.2 l (by omega)
  exact ⟨u, hu, v, hv, hst, by rw [eq _ (by omega), hvu, eq u (by omega), eq v (by omega)]⟩

theorem exists_chain (s : Bool) (hn : 0 < n) : ∃ r, Reaches s n r := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, fun _ => 1, ⟨rfl, by simp⟩, rfl⟩
  | succ n _ ih =>
    obtain ⟨r, a, h, ha⟩ := ih
    obtain ⟨b, hb, _, e⟩ := h.append (le_refl r) (Nat.zero_le r) (fun _ => rfl)
    exact ⟨r+1, b, hb, by rw [e, ha, h.1]⟩

theorem minimal (s : Bool) (hn : 0 < n) : Reaches s n (length s n) := by
  classical
  unfold length
  rw [dite_eq_left (exists_chain s hn)]
  exact Nat.find_spec _

theorem Reaches.le (h : Reaches s n r) : length s n ≤ r := by
  classical
  have ex : ∃ j, Reaches s n j := ⟨r, h⟩
  unfold length
  rw [dite_eq_left ex]
  exact Nat.find_min' ex h

theorem Reaches.pos (h : Reaches s n r) : 0 < n := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ha.positive le_rfl

theorem Chain.doubles (h : Chain s a r) (k : ℕ) :
    ∃ b, Chain s b (r + k) ∧ (∀ i ≤ r, b i = a i) ∧ b (r + k) = 2 ^ k * a r := by
  induction k with
  | zero => exact ⟨a, h, fun _ _ => rfl, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb, he, hend⟩ := ih
    obtain ⟨c, hc, hcb, hlast⟩ := hb.append (le_refl _) (le_refl _) (fun _ => rfl)
    refine ⟨c, hc, fun i hi => (hcb i (by omega)).trans (he i hi), ?_⟩
    rw [← Nat.add_assoc, hlast, hend, pow_succ]
    ring

theorem Reaches.doubles (h : Reaches s n r) (k : ℕ) :
    Reaches s (2^k * n) (r+k) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, _, hlast⟩ := ha.doubles k
  exact ⟨b, hb, hlast⟩

theorem Reaches.increment (h : Reaches s n r) : Reaches s (2^2*n) (r+3) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, hba, h2⟩ := ha.append (le_refl _) (le_refl _) (fun _ => rfl)
  obtain ⟨c, hc, hcb, h3⟩ := hb.append (le_refl _) (Nat.le_succ r) (fun _ => rfl)
  obtain ⟨d, hd, _, h4⟩ := hc.append (le_refl _) (show r ≤ r+2 by omega) (fun _ => rfl)
  refine ⟨d, hd, ?_⟩
  rw [show r+3 = r+1+1+1 by rfl, h4, h3, h2, hcb r (by omega), hba r le_rfl]
  ring

theorem log_doubles (hn : 0 < n) (k : ℕ) :
    Real.logb 2 ((2^k * n : ℕ) : ℝ) = k + Real.logb 2 n := by
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

theorem padded_iff {x : ℝ} :
    x ∈ padded s ↔ ∃ n r : ℕ, Reaches s n r ∧ x = (r : ℝ) - Real.logb 2 n := by
  constructor
  · rintro ⟨n, hn, k, rfl⟩
    induction k with
    | zero => exact ⟨n, _, minimal s hn, by simp [defect]⟩
    | succ k ih =>
      obtain ⟨m, r, h, eq⟩ := ih
      refine ⟨_, _, h.increment, ?_⟩
      rw [log_doubles h.pos]
      push_cast
      linarith
  · rintro ⟨n, r, h, rfl⟩
    refine ⟨n, h.pos, r-length s n, ?_⟩
    rw [Nat.cast_sub h.le, defect]
    ring

end AdditionDefects
