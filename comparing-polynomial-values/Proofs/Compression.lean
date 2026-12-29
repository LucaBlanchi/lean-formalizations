module

public import Proofs.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Path compression in the projected logarithmic coordinates. -/
@[expose] public section
namespace AMC

variable {a : ℕ → ℕ} {y : ℕ → ℝ} {r i K : ℕ}

/-- A projected summation either preserves its actual operands or copies one.
A multiplication becomes addition on the logarithmic scale. -/
def Compatible (a : ℕ → ℕ) (y : ℕ → ℝ) (K i : ℕ) : Prop :=
  (∃ j ≤ i, y (i+1) = y j ∧ a j ≤ a (i+1)) ∨
  (∃ j ≤ i, ∃ k ≤ i,
    (a (i+1) = a j * a k ∧ y (i+1) = y j + y k) ∨
    (i+1 ≤ K ∧ a (i+1) = a j + a k ∧ y (i+1) = lg (a (i+1)) ∧ y j = lg (a j) ∧ y k = lg (a k)))

theorem lg_inj {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : lg m = lg n) : m = n := by
  have hc : (m:ℝ) = n := Real.logb_injOn_pos (by norm_num : (1:ℝ) < 2)
    (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity) e
  exact_mod_cast hc

theorem compress (ha : Chain a r) (hy0 : y 0 = 0)
    (hy : ∀ i < r, Compatible a y K i) (hi : i ≤ r) :
    ∃ b : ℕ → ℕ, ∃ l ≤ i, Chain b l ∧
      (∀ j ≤ i, ∃ t ≤ l, lg (b t) = y j) ∧
      (∀ j ≤ i, y j ≤ lg (a j)) ∧
      (l = i → ∀ j ≤ i, y j = lg (a j)) := by
  induction i with
  | zero =>
    exact ⟨fun _ => 1,0,le_rfl,⟨rfl,by simp⟩,by simp [hy0],by simp [hy0,ha.1],
      by simp [hy0,ha.1]⟩
  | succ i ih =>
    obtain ⟨b,l,hl,hb,hp,hbound,hfull⟩ := ih (by omega)
    rcases hy i hi with ⟨j,hj,he,hj'⟩|⟨j,hj,k,hk,op⟩
    · refine ⟨b,l,by omega,hb,?_,?_,by omega⟩
      · intro t ht
        by_cases e : t = i+1
        · rw [e,he]
          exact hp j hj
        exact hp t (by omega)
      · intro t ht
        by_cases e : t = i+1
        · rw [e,he]
          exact (hbound j hj).trans (lg_mono (ha.pos (by omega)) hj')
        exact hbound t (by omega)
    obtain ⟨u,hu,eu⟩ := hp j hj
    obtain ⟨v,hv,ev⟩ := hp k hk
    have hu' := hb.pos hu
    have hv' := hb.pos hv
    have hj' := ha.pos (by omega : j ≤ r)
    have hk' := ha.pos (by omega : k ≤ r)
    have data : ∃ w, (w = b u + b v ∨ w = b u * b v) ∧ lg w = y (i+1) ∧
        y (i+1) ≤ lg (a (i+1)) ∧ (l = i → y (i+1) = lg (a (i+1))) := by
      rcases op with ⟨e,ey⟩|⟨_,e,ey,ej,ek⟩
      · refine ⟨_,.inr rfl,by rw [lg_prod hu' hv',eu,ev,ey],?_,?_⟩
        · rw [e,lg_prod hj' hk',ey]
          exact add_le_add (hbound j hj) (hbound k hk)
        intro eq
        rw [e,lg_prod hj' hk',ey,hfull eq j hj,hfull eq k hk]
      · have ue := lg_inj hu' hj' (eu.trans ej)
        have ve := lg_inj hv' hk' (ev.trans ek)
        exact ⟨a (i+1),.inl (by rw [e,ue,ve]),ey.symm,ey.le,fun _ => ey⟩
    obtain ⟨w,hw,ew,bw,fw⟩ := data
    obtain ⟨c,hc,hcb,e⟩ := hb.append hu hv hw
    refine ⟨c,l+1,by omega,hc,?_,?_,?_⟩
    · intro t ht
      by_cases last : t = i+1
      · exact ⟨_,le_rfl,by rw [e,ew,last]⟩
      obtain ⟨p,hp',ep⟩ := hp t (by omega)
      exact ⟨p,by omega,by rw [hcb p hp',ep]⟩
    · intro t ht
      by_cases last : t = i+1
      · rwa [last]
      exact hbound t (by omega)
    · intro eq t ht
      by_cases last : t = i+1
      · rw [last]; exact fw (by omega)
      exact hfull (by omega) t (by omega)

theorem shortening (ha : Chain a r) (hy0 : y 0 = 0)
    (hy : ∀ i < r, Compatible a y K i) (hne : 0 < y r) (hdiff : y r ≠ lg (a r)) :
    ∃ n l : ℕ, l < r ∧ 1 < n ∧ Reaches n l ∧ lg n = y r ∧ y r ≤ lg (a r) := by
  obtain ⟨b,l,hl,hb,hp,hbound,he⟩ := compress ha hy0 hy le_rfl
  have : l ≠ r := fun e => hdiff (he e r le_rfl)
  obtain ⟨t,ht,eq⟩ := hp r le_rfl
  have hbig : 1 < b t := by
    have := hb.pos ht
    by_contra! h
    rw [show b t = 1 by omega,lg_one] at eq
    exact hne.ne eq
  exact ⟨b t,t,by omega,hbig,⟨b,hb.take ht,rfl⟩,eq,hbound _ le_rfl⟩

theorem scale_eq {x : ℝ} {j i : ℕ} (h : j ≤ i) :
    x / 2^j / 2^(i-j) = x / 2^i := by
  rw [← div_mul_eq_div_div, ← pow_add, Nat.add_sub_of_le h]

theorem unscale {x : ℝ} {j i : ℕ} (h : j ≤ i) :
    x / 2^(i-j) * 2^i = x * 2^j := by
  conv_lhs => rhs; rw [← Nat.sub_add_cancel h,pow_add]
  field_simp

end AMC
