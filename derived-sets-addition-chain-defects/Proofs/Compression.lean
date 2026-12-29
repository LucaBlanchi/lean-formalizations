module

public import Proofs.Bound
public import Proofs.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Compress a chain of projected real values by redirecting copies and omitting zeros. -/
@[expose] public section
namespace AdditionDefects

variable {s : Bool} {a : ℕ → ℕ} {y : ℕ → ℝ} {r i : ℕ}

def Compatible (s : Bool) (a : ℕ → ℕ) (y : ℕ → ℝ) (i : ℕ) : Prop :=
  (s = true → y i ≠ 0) →
  (∃ j ≤ i, ∃ k ≤ i, (s = true → j = i) ∧ y j ≠ 0 ∧ y k ≠ 0 ∧
    a (i+1) = a j + a k ∧ y (i+1) = y j + y k) ∨
  ((s = true → y (i+1) = y i) ∧ (y (i+1) = 0 ∨ ∃ j ≤ i, y (i+1) = y j))

/-- The compressed chain represents all nonzero projected entries. Unless its
length decreased, the projected values are exactly the original entries. -/
theorem compress (ha : Chain s a r) (hy0 : y 0 = 1)
    (hy : ∀ i < r, Compatible s a y i) (hi : i ≤ r) :
    ∃ b : ℕ → ℕ, ∃ l ≤ i, Chain s b l ∧
      (∀ j ≤ i, y j ≠ 0 → ∃ t ≤ l, (b t : ℝ) = y j) ∧
      (s = true → (b l : ℝ) = y i) ∧
      (l = i → ∀ j ≤ i, y j = a j) := by
  induction i with
  | zero =>
    refine ⟨fun _ => 1, 0, le_rfl, ⟨rfl, by simp⟩, ?_, ?_, ?_⟩
    · simp [hy0]
    · simp [hy0]
    · simp [hy0, ha.1]
  | succ i ih =>
    obtain ⟨b, l, hl, hb, hprev, hstar, hall⟩ := ih (by omega)
    have hne : s = true → y i ≠ 0 := by
      intro h
      rw [← hstar h]
      exact_mod_cast (hb.positive le_rfl).ne'
    rcases hy i hi hne with ⟨j,hj,k,hk,hs,hj',hk',hae,hye⟩|⟨hs,he⟩
    · have hleft : ∃ t ≤ l, (s = true → t = l) ∧ (b t : ℝ) = y j := by
        by_cases h : s = true
        · exact ⟨l, le_rfl, fun _ => rfl, by rw [hs h, hstar h]⟩
        obtain ⟨t, ht, eq⟩ := hprev j hj hj'
        exact ⟨t, ht, by simp [h], eq⟩
      obtain ⟨t, ht, hst, et⟩ := hleft
      obtain ⟨u, hu, eu⟩ := hprev k hk hk'
      obtain ⟨c, hc, hcb, e⟩ := hb.append ht hu hst
      have hlast : (c (l+1) : ℝ) = y (i+1) := by rw [e, Nat.cast_add, et, eu, hye]
      refine ⟨c, l+1, by omega, hc, ?_, fun _ => hlast, ?_⟩
      · intro w hw hn
        by_cases h : w = i+1
        · exact ⟨l+1, le_rfl, h ▸ hlast⟩
        obtain ⟨p,hp,ep⟩ := hprev w (by omega) hn
        exact ⟨p, by omega, by rw [hcb p hp, ep]⟩
      · intro h w hw
        have hh := hall (by omega)
        by_cases h : w = i+1
        · rw [h, hye, hae, Nat.cast_add, hh j hj, hh k hk]
        exact hh w (by omega)
    · refine ⟨b, l, by omega, hb, ?_, fun h => (hstar h).trans (hs h).symm, by omega⟩
      intro w hw hn
      by_cases h : w = i+1
      · subst w
        obtain ⟨j, hj, hj'⟩ := he.resolve_left hn
        rw [hj'] at hn ⊢
        exact hprev j hj hn
      exact hprev w (by omega) hn

theorem shortening (ha : Chain s a r) (hy0 : y 0 = 1)
    (hy : ∀ i < r, Compatible s a y i)
    (hne : y r ≠ 0) (hdiff : y r ≠ (a r : ℝ)) :
    ∃ n l : ℕ, l < r ∧ Reaches s n l ∧ (n : ℝ) = y r := by
  obtain ⟨b,l,hl,hb,hp,_,he⟩ := compress ha hy0 hy le_rfl
  have : l ≠ r := fun e => hdiff (he e r le_rfl)
  obtain ⟨t,ht,eq⟩ := hp r le_rfl hne
  exact ⟨b t, t, by omega, ⟨b,hb.take ht,rfl⟩, eq⟩

theorem compatible_of_operands {j k : ℕ} (hj : j ≤ i) (hk : k ≤ i) (hs : s = true → j = i)
    (hae : a (i+1) = a j + a k) {u v : ℝ}
    (hu : u = y j ∨ (i+1-j > 1 ∧ u = 0))
    (hv : v = y k ∨ (i+1-k > 1 ∧ v = 0))
    (e : y (i+1) = u + v) : Compatible s a y i := by
  intro hprev
  have hst (h : s = true) : u = y i := by
    rcases hu with h'|⟨h',_⟩
    · rw [h', hs h]
    · have := hs h
      omega
  by_cases zu : u = 0
  · have hn : s ≠ true := fun h => hprev h ((hst h).symm.trans zu)
    refine .inr ⟨by simp [hn], ?_⟩
    rw [e, zu, zero_add]
    rcases hv with h|h
    · exact .inr ⟨k, hk, h⟩
    · exact .inl h.2
  have eu := hu.resolve_right fun h => zu h.2
  by_cases zv : v = 0
  · exact .inr ⟨fun h => by rw [e, zv, add_zero, hst h],
      .inr ⟨j,hj,by rw [e,zv,add_zero,eu]⟩⟩
  have ev := hv.resolve_right fun h => zv h.2
  exact .inl ⟨j,hj,k,hk,hs,eu ▸ zu,ev ▸ zv,hae,by rw [e,eu,ev]⟩

theorem scale_eq {x : ℝ} {j : ℕ} (hj : j ≤ i) :
    x / 2^j / 2^(i-j) = x / 2^i := by
  rw [← div_mul_eq_div_div, ← pow_add, Nat.add_sub_of_le hj]

theorem unscale {x : ℝ} {j : ℕ} (hj : j ≤ i) :
    (x / 2^(i-j)) * 2^i = x * 2^j := by
  have e : (2 : ℝ)^i = 2^j * 2^(i-j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  rw [e]
  field_simp

end AdditionDefects
