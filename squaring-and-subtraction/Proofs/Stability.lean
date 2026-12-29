module

public import Proofs.Deletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Stability, squaring orbits, and uniqueness of the stable representative. -/
@[expose] public section
namespace AMC
open Filter Set Topology

variable {n r : ℕ} {x : ℝ}

theorem exact_of_no_predecessor (hn : 1 < n) (h : Reaches n r)
    (hbad : (r:ℝ) - 1 - Real.logb 2 (lg n) - 1 ∉ padded) :
    length n = r ∧ Stable n := by
  have he (k : ℕ) : length (n^(2^k)) = r + k := by
    have hk := h.squares k
    refine le_antisymm hk.le ?_
    by_contra! hlt
    have hm := mem_padded (big_square hn k) (minimal (by positivity))
      (show length (n^(2^k)) ≤ r+k-1 by omega)
    rw [lg,log_square hn,Nat.cast_sub (by omega : 1 ≤ r+k),Nat.cast_add,Nat.cast_one] at hm
    apply hbad
    convert hm using 1
    unfold lg
    ring
  have e : length n = r := by simpa using he 0
  exact ⟨e,fun k => by rw [he,e]⟩

theorem Stable.no_predecessor (h : Stable n) (hn : 1 < n) : defect n - 1 ∉ padded := by
  intro hx
  obtain ⟨m,r,hm,hr,he⟩ := padded_iff.mp hx
  have g := hr.squares (length n)
  have ex : n^(2^(r+1)) = m^(2^(length n)) := by
    have ha := big_square hn (r+1)
    have hb := big_square hm (length n)
    apply lg_inj (by omega) (by omega)
    apply Real.logb_injOn_pos (by norm_num : (1:ℝ) < 2)
    · exact lg_pos ha
    · exact lg_pos hb
    rw [lg,lg,log_square hn,log_square hm,Nat.cast_add,Nat.cast_one]
    unfold defect at he
    linarith
  have le := g.le
  rw [← ex,h (r+1)] at le
  omega

theorem extension_result (h : Stable n) (hn : 1 < n) :
    ∀ᶠ k : ℕ in atTop, Stable (n^(2^k)+1) ∧ length (n^(2^k)+1) = length n + k + 1 := by
  have ev : ∀ᶠ k : ℕ in atTop, approach n (length n) k - 1 ∉ padded := by
    by_contra hf
    apply h.no_predecessor hn
    apply deletion_upper
    rw [mem_derivedSet,accPt_iff_frequently]
    have ht := (approach_limit hn (length n)).sub_const 1
    rw [add_sub_cancel_right] at ht
    apply ht.frequently
    exact (show ∃ᶠ k : ℕ in atTop, approach n (length n) k - 1 ∈ padded from hf).mono
      fun k hk => ⟨ne_of_lt (by change approach n (length n) k - 1 < (length n:ℝ)-1-Real.logb 2 (lg n); linarith [approach_lt hn (length n) k]),hk⟩
  filter_upwards [ev] with k hk
  exact (exact_of_no_predecessor (by have := big_square hn k; omega)
    ((minimal (by omega : 0 < n)).squares k).next hk).symm

theorem stable_decomposition (hx : x ∈ padded) :
    ∃ d ∈ stableDefects, ∃ k : ℕ, x = d + k := by
  obtain ⟨b,hb⟩ := exists_nat_gt x
  induction b generalizing x with
  | zero =>
    obtain ⟨n,hn,k,rfl⟩ := hx
    rw [Nat.cast_zero] at hb
    exact (not_lt.mpr (add_nonneg (defect_lower hn) (Nat.cast_nonneg k)) hb).elim
  | succ b ih =>
    by_cases h : x-1 ∈ padded
    · rw [Nat.cast_succ] at hb
      obtain ⟨d,hd,k,hk⟩ := ih h (by linarith)
      exact ⟨d,hd,k+1,by push_cast; linarith⟩
    obtain ⟨n,r,hn,hr,rfl⟩ := padded_iff.mp hx
    obtain ⟨e,hs⟩ := exact_of_no_predecessor hn hr h
    exact ⟨_,⟨n,hn,hs,rfl⟩,0,by simp [defect,e]⟩

theorem stable_unique {d e : ℝ} {j k : ℕ} (hd : d ∈ stableDefects) (he : e ∈ stableDefects)
    (h : d+j = e+k) : j = k := by
  obtain ⟨m,hm,hs,rfl⟩ := hd
  obtain ⟨n,hn,ht,rfl⟩ := he
  rcases lt_trichotomy j k with lt|eq|lt
  · exfalso
    apply hs.no_predecessor hm
    exact ⟨n,hn,k-(j+1),by rw [Nat.cast_sub lt,Nat.cast_succ]; linarith⟩
  · exact eq
  · exfalso
    apply ht.no_predecessor hn
    exact ⟨m,hm,j-(k+1),by rw [Nat.cast_sub lt,Nat.cast_succ]; linarith⟩

theorem orbit_min (hn : 1 < n) :
    ∃ j : ℕ, Stable (n^(2^j)) ∧ ∀ k : ℕ, defect (n^(2^j)) ≤ defect (n^(2^k)) := by
  have nonneg (k : ℕ) : k ≤ length (n^(2^k)) := by
    have hl := defect_lower (big_square hn k)
    rw [defect,log_square hn] at hl
    have h1 : 1 ≤ lg n := by
      rw [← lg_two]
      exact lg_mono (by decide) hn
    have h2 := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1
    unfold lg at h2
    exact_mod_cast (show (k:ℝ) ≤ length (n^(2^k)) by linarith)
  classical
  let d (k : ℕ) := length (n^(2^k)) - k
  have ex : ∃ t : ℕ, ∃ k, d k = t := ⟨d 0,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec ex
  have le (k : ℕ) : length (n^(2^j)) + k ≤ length (n^(2^k)) + j := by
    have h : d j ≤ d k := hj.le.trans (Nat.find_min' ex ⟨k,rfl⟩)
    have := nonneg j
    have := nonneg k
    unfold d at h
    omega
  refine ⟨j,?_,?_⟩
  · intro k
    refine le_antisymm ((minimal (by positivity : 0 < n^(2^j))).squares k).le ?_
    rw [← pow_mul,← pow_add]
    have := le (j+k)
    omega
  intro k
  rw [defect,defect,log_square hn,log_square hn]
  have h : (length (n^(2^j)):ℝ) + k ≤ length (n^(2^k)) + (j:ℝ) := by exact_mod_cast le k
  linarith

end AMC
