module

public import Proofs.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Persistent gaps between ordinary and stable lengths. -/
@[expose] public section
namespace AMC
open Filter Set Topology

theorem tower_chain (t : ℕ) :
    ∃ a : ℕ → ℕ, Chain a (1+t) ∧ ∀ j ≤ t, a (1+j) = tower j := by
  induction t with
  | zero =>
    obtain ⟨a,ha,e⟩ := tower_reaches 0
    exact ⟨a,ha,fun j hj => by rw [show j = 0 by omega]; exact e⟩
  | succ t ih =>
    obtain ⟨a,ha,e⟩ := ih
    obtain ⟨b,hb,hba,eb⟩ := ha.append (le_refl _) (le_refl _) (.inr rfl)
    refine ⟨b,hb,fun j hj => ?_⟩
    by_cases h : j ≤ t
    · rw [hba _ (by omega),e _ h]
    rw [show j = t+1 by omega,← add_assoc,eb,e t le_rfl,tower_add,pow_one,sq]

theorem shifted_fast (Y : ℕ) (hy : 2 ≤ Y) : Fast (fun x => quartic 1 (x+Y)) := by
  obtain ⟨b,c,hb,hc,e⟩ := shifted_formula hy
  have y := quartic_large (Or.inl rfl) hy
  simp_rw [e]
  exact ((Fast.id.pow 4).add (Fast.id.mul
    ((((Fast.const (4*Y+2) (by omega)).mul (Fast.id.pow 2)).add
      ((Fast.const b hb).mul Fast.id)).add (Fast.const c hc)))).add
      (Fast.const _ (by omega))

theorem shifted_square : ∃ C : ℕ, ∀ t s : ℕ, s ≤ t →
    length (quartic 1 (tower t + tower s)^2) ≤ t+C := by
  obtain ⟨C,hC⟩ := fast_expanded
  refine ⟨C+2,fun t s hs => ?_⟩
  obtain ⟨a,ha,e⟩ := tower_chain t
  obtain ⟨b,hb,_,eb⟩ := ha.append (le_refl _) (show 1+s ≤ 1+t by omega) (.inl rfl)
  obtain ⟨c,l,_,hl,hc,_,ec⟩ := hC hb (le_refl _)
  have he : Reaches (quartic 1 (tower t + tower s)^2) l := by
    refine ⟨c,hc,?_⟩
    rw [ec,eb,e t le_rfl,e s hs,quartic_square (by have := tower_big t; omega)]
  exact he.le.trans (by omega)

theorem power_size {n t : ℕ} (ht : tower t ≤ n) (j : ℕ) :
    t+j ≤ length (n^(2^j)) := by
  have := tower_big t
  have hn : 0 < n := by omega
  obtain ⟨a,ha,e⟩ := minimal (show 0 < n^(2^j) by positivity)
  apply tower_le.mp
  rw [tower_add]
  exact (Nat.pow_le_pow_left ht _).trans
    (e.ge.trans ((le_high le_rfl).trans (ha.size le_rfl)))

theorem stable_bound {n t : ℕ} (ht : tower t ≤ n) : t ≤ stableLength n := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨j,rfl⟩
  exact Nat.le_sub_of_add_le (power_size ht j)

theorem stable_upper (n j : ℕ) : stableLength n ≤ length (n^(2^j)) - j :=
  Nat.sInf_le ⟨j,rfl⟩

theorem stable_eventually {n : ℕ} (hn : 1 < n) :
    ∀ᶠ j : ℕ in atTop, length (n^(2^j)) = stableLength n + j := by
  have h : stableLength n ∈ Set.range (fun j : ℕ => length (n^(2^j)) - j) :=
    Nat.sInf_mem (Set.range_nonempty _)
  obtain ⟨i,hi⟩ := h
  change length (n^(2^i)) - i = stableLength n at hi
  have hp := power_size (show tower 0 ≤ n from hn)
  filter_upwards [eventually_ge_atTop i] with j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hle := ((minimal (show 0 < n^(2^i) by positivity)).squares k).le
  rw [← pow_mul,← pow_add] at hle
  have := hp i
  have := hp (i+k)
  have := stable_upper n (i+k)
  omega

theorem gain_persistent (g : ℕ) :
    ∃ j > g, ∀ N : ℕ, ∃ n > N, 1 < n ∧ gain n = j := by
  obtain ⟨C,hC⟩ := shifted_square
  obtain ⟨s,hs⟩ := shifted_diverges (C+g)
  obtain ⟨M,hM⟩ := (shifted_fast _ (tower_big s)).bound
  let f (t : ℕ) := quartic 1 (tower t + tower s)
  have large (t : ℕ) : tower t ≤ f t := by
    have := tower_big t
    exact (Nat.le_add_right _ (tower s)).trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans
      (quartic_large (Or.inl rfl) (by omega)).le)
  have h : ∀ᶠ t : ℕ in atTop, g < gain (f t) ∧ gain (f t) ≤ M := by
    filter_upwards [hs,eventually_ge_atTop s] with t ht ht'
    have h₁ : stableLength (f t) ≤ t+C :=
      (stable_upper (f t) 1).trans ((Nat.sub_le _ _).trans (hC t s ht'))
    have h₂ : length (f t) ≤ t+M := hM t
    have h₃ : t+(C+g) < length (f t) := ht
    have := stable_bound (large t)
    unfold gain
    omega
  have ex : ∃ j ∈ Ioc g M, ∃ᶠ t : ℕ in atTop, gain (f t) = j := by
    by_contra! hno
    have hn : ∀ᶠ t : ℕ in atTop, ∀ j ∈ Ioc g M, ¬ gain (f t) = j :=
      (eventually_all_finite (finite_Ioc g M)).mpr (fun j hj => hno j hj)
    obtain ⟨t,ht,ht'⟩ := (h.and hn).exists
    exact ht' _ ht rfl
  obtain ⟨j,hj,hf⟩ := ex
  refine ⟨j,hj.1,fun N => ?_⟩
  obtain ⟨t,ht,he⟩ := frequently_atTop.mp hf (N+1)
  exact ⟨f t,ht.trans ((tower_strict.id_le t).trans (large t)),
    (tower_big t).trans (large t),he⟩

end AMC
