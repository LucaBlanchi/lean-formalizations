module

public import Proofs.Deletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Stable defects are precisely the padded defects without a predecessor at distance one. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology

variable {s : Bool} {n r : ℕ} {x : ℝ}

theorem exact_of_no_predecessor (h : Reaches s n r)
    (hbad : (r:ℝ) - Real.logb 2 n - 1 ∉ padded s) :
    length s n = r ∧ Stable s n := by
  have he (k : ℕ) : length s (2^k * n) = r + k := by
    have hk := h.doubles k
    refine le_antisymm hk.le ?_
    by_contra! hlt
    have hm := mem_padded (minimal s hk.pos)
      (show length s (2^k * n) ≤ r+k-1 by omega)
    rw [log_doubles h.pos, Nat.cast_sub (by omega : 1 ≤ r+k),
      Nat.cast_add, Nat.cast_one] at hm
    apply hbad
    convert hm using 1
    ring
  have e : length s n = r := by simpa using he 0
  exact ⟨e,fun k => by rw [he,e]⟩

theorem Stable.no_predecessor (h : Stable s n) (hn : 0 < n) :
    defect s n - 1 ∉ padded s := by
  intro hx
  obtain ⟨m,r,hm,he⟩ := padded_iff.mp hx
  have g := hm.doubles (length s n)
  have ex : 2^(r+1)*n = 2^(length s n)*m := by
    have hc : ((2^(r+1)*n:ℕ):ℝ) = ((2^(length s n)*m:ℕ):ℝ) := by
      apply Real.logb_injOn_pos (by norm_num : (1:ℝ) < 2)
      · rw [mem_Ioi]; exact_mod_cast (show 0 < 2^(r+1)*n by positivity)
      · rw [mem_Ioi]; exact_mod_cast g.pos
      rw [log_doubles hn,log_doubles hm.pos,Nat.cast_add,Nat.cast_one]
      unfold defect at he
      linarith
    exact_mod_cast hc
  have le := g.le
  rw [← ex,h (r+1)] at le
  omega

theorem extension_result (h : Stable s n) (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, Stable s (2^k*n+n) ∧ length s (2^k*n+n) = length s n + k + 1 := by
  have ev : ∀ᶠ k : ℕ in atTop, approach (defect s n) k - 1 ∉ padded s := by
    by_contra hf
    apply h.no_predecessor hn
    apply deletion_upper
    rw [mem_derivedSet,accPt_iff_frequently]
    have ht := (approach_limit (defect s n)).sub_const 1
    rw [add_sub_cancel_right] at ht
    apply ht.frequently
    exact (show ∃ᶠ k : ℕ in atTop, approach (defect s n) k - 1 ∈ padded s from hf).mono
      fun k hk => ⟨ne_of_lt (by linarith [approach_lt (defect s n) k]),hk⟩
  filter_upwards [ev] with k hk
  rw [defect, approach_eq hn] at hk
  exact (exact_of_no_predecessor ((minimal s hn).extend k) hk).symm

theorem stable_decomposition (hx : x ∈ padded s) :
    ∃ d ∈ stableDefects s, ∃ k : ℕ, x = d + k := by
  obtain ⟨b,hb⟩ := exists_nat_gt x
  induction b generalizing x with
  | zero =>
    obtain ⟨n,hn,k,rfl⟩ := hx
    rw [Nat.cast_zero] at hb
    exact (not_lt.mpr (add_nonneg (defect_lower s hn) (Nat.cast_nonneg k)) hb).elim
  | succ b ih =>
    by_cases h : x-1 ∈ padded s
    · rw [Nat.cast_succ] at hb
      obtain ⟨d,hd,k,hk⟩ := ih h (by linarith)
      exact ⟨d,hd,k+1,by push_cast; linarith⟩
    obtain ⟨n,r,hr,rfl⟩ := padded_iff.mp hx
    obtain ⟨e,hs⟩ := exact_of_no_predecessor hr h
    exact ⟨_,⟨n,hr.pos,hs,rfl⟩,0,by simp [defect,e]⟩

end AdditionDefects
