module

public import Proofs.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform first-order logarithmic asymptotics. -/
@[expose] public section
namespace ChainLengths
open Finset Real

variable {N s L t : ℕ} {x η : ℝ}

theorem count_mono {f : ℕ → ℕ} (ht : t ≤ s) : count f N t ≤ count f N s := by
  refine card_le_card ?_
  intro n hn
  obtain ⟨hl,hr⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hl,hr.trans (Nat.add_le_add_left ht _)⟩

theorem clip_count (he : 0 < η) (he' : 3*η < 1) (hs : 1 ≤ s)
    (hx : 0 < x) (h : x ≤ η*N) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ (t:ℝ) ≤ (1-η)*N/x ∧
      (1-2*η)*min (s*x) N ≤ (t:ℝ)*x := by
  have ep : 0 < 1-η := by linarith
  have u : 1 ≤ (1-η)*N/x := by
    rw [le_div_iff₀ hx]
    nlinarith only [h,mul_le_mul_of_nonneg_right (by linarith : η ≤ 1-η)
      (Nat.cast_nonneg (α:=ℝ) N)]
  let b := ⌊(1-η)*N/x⌋₊
  have eb : 1 ≤ b := (Nat.le_floor (by simpa using u))
  have upper : (b:ℝ) ≤ (1-η)*N/x := Nat.floor_le (by positivity)
  have lower : (1-η)*N < (b+1)*x :=
    (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  refine ⟨min s b,le_min hs eb,min_le_left _ _,
    (Nat.cast_le.mpr (min_le_right _ _)).trans upper,?_⟩
  have hp : 0 ≤ 1-2*η := by linarith
  rcases le_total s b with hl|hl
  · rw [min_eq_left hl]
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hp) ?_
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  rw [min_eq_right hl]
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hp) ?_
  linarith

theorem large_logs (he : 0 < η) (y : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧ 0 < logb 2 N ∧ y ≤ η * logb 2 N ∧ logb 2 N ≤ η*N := by
  obtain ⟨M,hm⟩ := exists_nat_gt (max (513:ℝ) (max y 1/η))
  have ml := (le_max_left _ _).trans hm.le
  have mp : 513 ≤ M := by exact_mod_cast ml
  refine ⟨2^M,?_⟩
  intro N hN
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hl' : (M:ℝ) ≤ Nat.log 2 N := by exact_mod_cast hl
  have aux := (div_le_iff₀ he).mp ((le_max_right _ _).trans hm.le)
  have hx := (log_two hn).1
  have hx' := (log_two hn).2
  have hy : max y 1 ≤ η*logb 2 N := by
    rw [mul_comm]
    exact aux.trans (mul_le_mul_of_nonneg_right (hl'.trans hx) he.le)
  have xp : 0 < logb 2 N := by linarith
  refine ⟨hn,xp,(le_max_left _ _).trans hy,?_⟩
  have h₁ : (Nat.log 2 N : ℝ)^4 ≤ N := by
    exact_mod_cast (log_fourth (mp.trans hl)).trans (Nat.pow_log_le_self _ hn.ne')
  have e : (logb 2 N)^2 ≤ N := by
    nlinarith only [h₁,hl',ml,sq_nonneg ((Nat.log 2 N:ℝ)^2-2),
      sq_nonneg ((Nat.log 2 N:ℝ)-2),pow_le_pow_left₀ xp.le hx' 2]
  nlinarith only [mul_le_mul_of_nonneg_left e he.le,
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hy) xp.le]

theorem uniform_counts {ε : ℝ} (hp : 0 < ε) (hu : ε < 1) :
    ∃ N₀ : ℕ, ∀ N s : ℕ, N₀ ≤ N → 1 ≤ s →
      let m := min (s * logb 2 N) N
      (1-ε)*m ≤ logb 2 (count length N s) ∧
      logb 2 (count length N s) ≤ logb 2 (count stableLength N s) ∧
      logb 2 (count stableLength N s) ≤ (1+ε)*m := by
  let η := ε/3
  have he : 0 < η := by unfold η;linarith
  obtain ⟨c,hc,M,lo⟩ := lower_count he (by unfold η;linarith)
  obtain ⟨C,hC,up⟩ := upper_count
  obtain ⟨L,hl⟩ := large_logs he (max (-(logb 2 c)) (logb 2 C))
  refine ⟨max M L,?_⟩
  intro N s hN hs m
  have h := le_of_max_le_left hN
  obtain ⟨hn,hx,hb,hy⟩ := hl N (le_of_max_le_right hN)
  obtain ⟨t,ht,ht',ht'',ht'''⟩ := clip_count he (by unfold η;linarith) hs hx hy
  have ll := (lo N t h ht ht'').trans (Nat.cast_le.mpr (count_mono ht'))
  have le : (count length N s:ℝ) ≤ count stableLength N s :=
    Nat.cast_le.mpr (standard_le_stable _ _)
  have pos := lt_of_lt_of_le (by positivity) ll
  have low := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) ll
  rw [logb_pow,logb_mul hc.ne' (by positivity)] at low
  have heq : ε = 3*η := by unfold η;ring
  have hmp : 0 ≤ m := le_min (by positivity) (by positivity)
  refine ⟨?_,logb_le_logb_of_le (by norm_num) pos le,?_⟩
  · have cmp := (le_max_left _ _).trans hb
    have e : (1-η)*((t:ℝ)*logb 2 N) ≤ (t:ℝ)*(logb 2 c+logb 2 N) := by
      linarith only [mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α:=ℝ) t)]
    have e' := mul_le_mul_of_nonneg_left ht''' (by linarith : 0 ≤ 1-η)
    refine le_trans ?_ (e'.trans (e.trans low))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [heq,sq_nonneg η]) hmp
  have ut : (count stableLength N s:ℝ) ≤ ((C:ℝ)*N)^s := by exact_mod_cast up N s hn hs
  have u := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (pos.trans_le le) ut
  rw [logb_pow,logb_mul (by positivity) (by positivity)] at u
  have u' := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (pos.trans_le le)
    (show (count stableLength N s:ℝ) ≤ (2:ℝ)^N by exact_mod_cast count_total stableLength N s)
  rw [log_two_pow] at u'
  unfold m
  rcases le_total (s*logb 2 N) (N:ℝ) with h'|h'
  · rw [min_eq_left h']
    linarith only [u,mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hb)
      (Nat.cast_nonneg (α:=ℝ) s),mul_le_mul_of_nonneg_left
        (by linarith : η ≤ ε) (by positivity : 0 ≤ s*logb 2 N)]
  rw [min_eq_right h']
  exact u'.trans (le_mul_of_one_le_left (by positivity) (by linarith))

end ChainLengths
