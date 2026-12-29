module

public import Proofs.Gains
public import Proofs.Subtraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform separation below towers, even at stable cost. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {m n t C : ℕ}


open Filter Topology

theorem normalized (hn : 1<n) (hc : stableLength n ≤ t+C) :
    ∃ r a, Chain a r ∧ scale a r=lg n / 2^t / 2^C := by
  obtain ⟨j,hj⟩ := (stable_eventually hn).exists
  obtain ⟨a,ha,he⟩ := longer (by positivity : 0<n^(2^j))
    (show length (n^(2^j)) ≤ t+C+j by omega)
  refine ⟨_,_,ha,?_⟩
  rw [scale,he,lg_pow,pow_add,pow_add]
  push_cast
  field_simp

theorem forbidden (hm : 1<m) (C : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ t n : ℕ,1<n → stableLength n ≤ t+C → n<m^(2^t) →
      lg n / 2^t ≤ lg m - ε := by
  by_contra! h
  choose t n hn hc hu hl using fun i : ℕ => h ((1:ℝ)/2^i) (by positivity)
  choose r A ha hs using fun i => normalized (hn i) (hc i)
  have hp := lg_pos hm
  let δ := lg m / 2^C
  have hd : 0<δ := by unfold δ;positivity
  have ub (i) : scale (A i) (r i)<δ := by
    rw [hs]
    apply div_lt_div_of_pos_right _ (by positivity)
    apply (div_lt_iff₀ (by positivity : 0<(2:ℝ)^t i)).mpr
    have e : lg (n i) < lg (m^(2^t i)) := Real.logb_lt_logb (by norm_num)
      (by have := hn i;positivity) (by exact_mod_cast hu i)
    rw [lg_pow,mul_comm] at e
    push_cast at e;exact e
  have ht : Tendsto (fun i => scale (A i) (r i)) atTop (𝓝 δ) := by
    have hv : Tendsto (fun i : ℕ => (lg m - 1/(2:ℝ)^i)/2^C) atTop (𝓝 δ) := by
      simpa [δ] using ((tendsto_const_nhds (x:=lg m)).sub
        (vanishing (tendsto_const_nhds (x:=(1:ℝ))) (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id))).div_const ((2:ℝ)^C)
    refine hv.squeeze tendsto_const_nhds (fun i => ?_) (fun i => (ub i).le)
    rw [hs]
    exact div_le_div_of_nonneg_right (hl i).le (by positivity)
  obtain ⟨_,_,_,_,_,_,_,i,hi⟩ := limit_scaled hd ha (fun i => (ub i).ne) ht
  exact (ub i).not_ge hi

theorem stable_close (hm : 1<m) (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, m^(2^t) ≤ 2*n → n < m^(2^t) → t+C < stableLength n := by
  obtain ⟨ε,he,h⟩ := forbidden hm C
  have hv : Tendsto (fun i : ℕ => 1/(2:ℝ)^i) atTop (𝓝 0) :=
    vanishing (tendsto_const_nhds (x:=(1:ℝ))) tendsto_id
  filter_upwards [hv.eventually (gt_mem_nhds he),eventually_ge_atTop 1] with t ht ht' n hl hu
  have hn : 1<n := by
    have h' : (2:ℕ)^2 ≤ m^(2^t) :=
      (Nat.pow_le_pow_left hm 2).trans (Nat.pow_le_pow_right (by omega)
        (Nat.le_self_pow (by omega) _))
    omega
  by_contra! hb
  have hh := h t n hn hb hu
  have hx := lg_mono (by positivity) hl
  rw [lg_prod (by decide) (by omega),lg_two,lg_pow] at hx
  push_cast at hx
  have hs : lg m - 1/2^t ≤ lg n / 2^t := by
    field_simp;linarith
  change 1/(2:ℝ)^t < ε at ht
  linarith

end AMC.Simulation
