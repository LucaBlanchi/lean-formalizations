module

public import Proofs.Fast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A qualitative growing subtraction gap from one-sided compactness. -/
@[expose] public section
namespace AMC
open Filter Set Topology

theorem predecessor_bound (t : ℕ) :
    SignedReaches (tower t - 1) (1+t+1) ∧ tau (tower t - 1) ≤ 1+t+1 := by
  classical
  obtain ⟨a,ha,he⟩ := tower_reaches t
  let b (i : ℕ) : ℤ := if i ≤ 1+t then (a i:ℤ) else ((tower t-1:ℕ):ℤ)
  have old (j : ℕ) (hj : j ≤ 1+t) : b j = (a j:ℤ) := ite_eq_left hj
  have last : b (1+t+1) = ((tower t-1:ℕ):ℤ) := ite_eq_right (by omega)
  have e0 : b 0 = 1 := by rw [old 0 (by omega),ha.1,Nat.cast_one]
  have h : SignedReaches (tower t-1) (1+t+1) := by
    refine ⟨b,e0,last,?_⟩
    intro i hi
    by_cases h : i = 1+t
    · subst i
      exact ⟨_,le_rfl,0,Nat.zero_le _,.inr (.inr (by
        rw [last,old _ le_rfl,e0,he,Nat.cast_sub (by have := tower_big t; omega),Nat.cast_one]))⟩
    obtain ⟨j,hj,k,hk,e⟩ := ha.2 i (by omega)
    refine ⟨j,hj,k,hk,?_⟩
    rw [old _ (by omega),old _ (by omega),old _ (by omega)]
    rcases e with e|e
    · exact .inl (by rw [e,Nat.cast_add])
    exact .inr (.inl (by rw [e,Nat.cast_mul]))
  refine ⟨h,?_⟩
  rw [tau,dite_eq_left (show ∃ r, SignedReaches (tower t-1) r from ⟨_,h⟩)]
  exact Nat.find_min' _ h

/-- All values in a fixed multiplicative interval just below a repeated square
eventually cost more than the number of squarings plus any prescribed constant. -/
theorem below_tower {m : ℕ} (hm : 1 < m) (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, m^(2^t) ≤ 2*n → n < m^(2^t) → t+C < length n := by
  by_contra hno
  have pick (i : ℕ) : ∃ t ≥ i, ∃ n : ℕ, m^(2^t) ≤ 2*n ∧ n < m^(2^t) ∧ length n ≤ t+C := by
    by_contra! h
    apply hno
    filter_upwards [eventually_ge_atTop i] with t ht n hlo hhi
    exact h t ht n hlo hhi
  choose t hge n hlo hhi hle using pick
  have pos (i : ℕ) : 0 < n i := by have := hlo i; have := big_square hm (t i); omega
  have ex (i : ℕ) : ∃ a : ℕ → ℕ, Chain a (t i+C) ∧ a (t i+C) = n i :=
    longer (pos i) (hle i)
  choose A hc ha using ex
  let δ : ℝ := lg m / 2^C
  have hd : 0 < δ := div_pos (lg_pos hm) (by positivity)
  have eq (i : ℕ) : lg (m^(2^t i)) / 2^(t i+C) = δ := by
    unfold δ
    rw [lg_pow,pow_add]
    push_cast
    field_simp
  have lt (i : ℕ) : scale (A i) (t i+C) < δ := by
    rw [scale,ha,← eq i]
    exact div_lt_div_of_pos_right (Real.logb_lt_logb (by norm_num)
      (by exact_mod_cast pos i) (by exact_mod_cast hhi i)) (by positivity)
  have ht : Tendsto (fun i => scale (A i) (t i+C)) atTop (𝓝 δ) := by
    have hu : Tendsto (fun i => δ - 1/(2:ℝ)^(t i+C)) atTop (𝓝 δ) := by
      have up : Tendsto (fun i => t i+C) atTop atTop :=
        tendsto_atTop_mono (fun i => by change i ≤ t i+C; have := hge i; omega) tendsto_id
      simpa using (tendsto_const_nhds (x:=δ) |>.sub (vanishing
        (tendsto_const_nhds (x:=(1:ℝ))) up))
    refine hu.squeeze tendsto_const_nhds ?_ (fun i => (lt i).le)
    intro i
    change δ - 1/(2:ℝ)^(t i+C) ≤ scale (A i) (t i+C)
    rw [scale,ha,← eq i,← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h := lg_mono (show 0 < m^(2^t i) by positivity) (hlo i)
    rw [lg_prod (by decide) (pos i),lg_two] at h
    linarith
  obtain ⟨_,_,_,_,_,_,_,i,hi⟩ := limit_scaled hd hc (fun i => (lt i).ne) ht
  exact (lt i).not_ge hi

theorem subtraction_gap_result (g : ℕ) :
    ∀ᶠ t : ℕ in atTop, tau (tower t - 1) + g < length (tower t - 1) := by
  filter_upwards [below_tower (show 1 < 2 by decide) (2+g)] with t ht
  have := tower_big t
  change ∀ n, tower t ≤ 2*n → n < tower t → _ at ht
  have h := ht (tower t-1) (by omega) (by omega)
  have := (predecessor_bound t).2
  omega

end AMC
