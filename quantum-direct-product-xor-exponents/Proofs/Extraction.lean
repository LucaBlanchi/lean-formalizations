module

public import Proofs.Tilt
public import Proofs.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extracting the optimal exponent. The loss of the one-shot bound
vanishes on tensor powers. The zero-rate endpoint uses the same one-shot
bound at a vanishing discount. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X Y A : Type} [Fintype X] [Nonempty X] [Fintype A] [Fintype Y] [Nonempty Y]
    {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X} {s b d z r : ℝ}

omit [Nonempty X] [Fintype A] [Fintype Y] in
theorem flow_bound {n : ℕ} (T : Transfer enc Y z) (hp : law p)
    (hb : 0 < b) (hb' : b ≤ 1) (hs : 0 < s) (hs' : s < 1) (hz : z = s*b)
    (h : ∀ t f,Search enc R n t f → (b^2)^t * payoff p f ≤ d) :
    (1-s)^2 * (T.score R p)^n ≤ d := by
  obtain ⟨S,he⟩ := T.repeat_score R p n
  rw [← he]
  exact S.score_discount hp hb.le hb' hs.le hs' hz h

theorem exponential_comparison {a t d : ℝ} (ha : 0 < a) (ht : 0 < t) (_hd : 0 ≤ d)
    (h : ∀ n : ℕ,0 < n → a*t^n ≤ d^n) : t ≤ d := by
  by_contra! htd
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (lt_min ha zero_lt_one) (show d/t < 1 by
    exact (div_lt_one ht).mpr htd)
  have he : n ≠ 0 := by
    intro he
    rw [he,pow_zero] at hn
    exact hn.not_ge (min_le_right _ _)
  rw [div_pow] at hn
  exact ((div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hn (min_le_left _ _))).not_ge (h n (by omega))

theorem discounted (hp : law p) (hb : 0 < b) (hb' : b ≤ 1) (hs : 0 < s) (hs' : s < 1)
    (hd : 0 ≤ d)
    (h : ∀ n : ℕ,0 < n → ∀ t f,Search enc R n t f → (b^2)^t * payoff p f ≤ d^n) :
    value enc R p (s*b) ≤ d := by
  by_contra! hu
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  have hz : s*b < 1 := (mul_le_of_le_one_right hs.le hb').trans_lt hs'
  obtain ⟨w,hw,hw'⟩ := flow_exists hp (mul_pos hs hb) hz ha'
  obtain ⟨T,he⟩ := score_exists w hw
  have hh : d < T.score R p := by rw [he];exact ha.trans_le hw'
  exact hh.not_ge (exponential_comparison (pow_pos (sub_pos.mpr hs') _) (hd.trans_lt hh) hd
    fun n hn => flow_bound T hp hb hb' hs hs' rfl (h n hn))

theorem small_discount (hp : law p) (hb : 0 < b) (hb' : b ≤ 1) (hs : 0 < s) (hs' : s < 1)
    (h : ∀ t f,Search enc R 1 t f → (b^2)^t * payoff p f ≤ d) :
    (1-s)^2 * value enc R p (s*b) ≤ d := by
  have hpos : 0 < (1-s)^2 := pow_pos (sub_pos.mpr hs') _
  rw [← le_div_iff₀' hpos]
  by_contra! hu
  have hz : s*b < 1 := (mul_le_of_le_one_right hs.le hb').trans_lt hs'
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  obtain ⟨w,hw,hw'⟩ := flow_exists hp (mul_pos hs hb) hz ha'
  obtain ⟨T,he⟩ := score_exists w hw
  have hle := flow_bound T hp hb hb' hs hs' rfl h
  rw [pow_one,he] at hle
  exact ha.not_ge (hw'.trans ((le_div_iff₀' hpos).mpr hle))

end DirectProduct
