module

public import Proofs.Tree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform lower bound throughout the subcritical range. -/
@[expose] public section
namespace ChainLengths
open Finset Real
open scoped Classical

variable {s Q L A k h X Y N : ℕ}

theorem depth (ha : 16 ≤ A) (hq : 2*(8*A)^2 ≤ Q) (hl : L ≤ Q^2) :
    ∃ h, 4*A*2^h ≤ Q ∧ L+Q ≤ A^h := by
  let h := Nat.log 2 (Q/(4*A))
  have hp : 0 < 4*A := by positivity
  have ht : 4*A ≤ Q := by nlinarith
  have hu : 2^h ≤ Q/(4*A) := Nat.pow_log_le_self _ (Nat.div_pos ht hp).ne'
  have hv : Q/(4*A) < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨h,(Nat.mul_le_mul_left _ hu).trans (Nat.mul_div_le _ _),?_⟩
  have hs : Q ≤ (8*A)*2^h := by
    have := (Nat.div_lt_iff_lt_mul hp).mp hv
    rw [pow_succ] at this
    linarith
  have hq' : 1 ≤ Q := by omega
  have hs' := Nat.pow_le_pow_left hs 4
  rw [mul_pow,← pow_mul (2:ℕ),mul_comm h 4,pow_mul] at hs'
  have h₁ : 2*(8*A)^4 ≤ Q^2 := by
    have := Nat.pow_le_pow_left hq 2
    linarith only [this,Nat.zero_le ((8*A)^4)]
  have h₂ : Q ≤ Q^2 := by nlinarith
  have h₃ := Nat.mul_le_mul (show L+Q ≤ 2*Q^2 by omega) h₁
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*(8*A)^4)
  have he := Nat.mul_le_mul_left ((8*A)^4) (Nat.pow_le_pow_left ha h)
  norm_num at hs'
  linarith only [h₃,hs',he]

theorem many_ends (ha : 16 ≤ A) (hs : s ≤ 2^L) (hq : 2*(8*A)^2 ≤ Q) (hl : L ≤ Q^2) :
    Many ((s*Q)^s) ((16*A)^s) (Ready A L Q s) := by
  obtain ⟨h,hq',hl'⟩ := depth ha hq hl
  have r := tree ha hs hq'
  have he : loss A L Q h s ≤ 2^s := Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left (s/A^h) hl').trans (Nat.div_mul_le_self _ _))
  refine r.weaken ?_ (by unfold loss;positivity) (fun _ x => x)
  apply Nat.mul_le_mul_left
  rw [show 16*A = 8*A*2 by omega,mul_pow (8*A) 2]
  exact Nat.mul_le_mul_left _ he

theorem packed_ends (ha : 16 ≤ A) (hs : s ≤ 2^L) (hq : 2*(8*A)^2 ≤ Q) (hl : L ≤ Q^2)
    (hu : room A L Q s ≤ N+1) :
    (s*Q)^s ≤ count length N s * (16*A)^s := by
  obtain ⟨S,hc,he⟩ := many_ends ha hs hq hl
  let f (Y : ℕ) := 2^(N-Nat.log 2 Y)*Y
  refine hc.trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn f ?_ ?_))
  · intro Y hy
    have h := he _ hy
    obtain ⟨D,_,_,hd⟩ := h.stock
    have t := hd.pad (odd_positive h.odd) (h.bound.trans_le (Nat.pow_le_pow_right (by decide) hu))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨t.1,t.2.1⟩,t.2.2⟩
  exact fun _ hx _ hy e => (odd_shift (he _ hx).odd (he _ hy).odd e).2

theorem room_budget (ha : 16 ≤ A) (hq : 8 ≤ Q) (hQ : A*s*Q ≤ N)
    (hs : A*(s*L)+10*N ≤ A*N) : room A L Q s ≤ N+1 := by
  have div : A*(s/A) ≤ s := Nat.mul_div_le _ _
  have div' : 16*(s/A) ≤ s := (Nat.mul_le_mul_right _ ha).trans div
  have hc : s*L ≤ N := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < A)
  have he := (Nat.mul_le_mul_right L div).trans hc
  have ht := Nat.mul_le_mul (show s + 4*(s/A) ≤ 2*s by omega) (show 2*Q+8 ≤ 3*Q by omega)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
  unfold room
  linarith only [he,hs,hQ,Nat.mul_le_mul_left A ht]

theorem lower_nat (ha : 16 ≤ A) (hs : 1 ≤ s) (hL : 2*(8*A)^2*A ≤ Nat.log 2 N)
    (h : A*(s*Nat.log 2 N)+10*N ≤ A*N) :
    N^s ≤ count length N s * (32*A^2)^s := by
  let L := Nat.log 2 N
  let Q := N/(A*s)
  have l : 2*(8*A)^2 ≤ L := (Nat.le_mul_of_pos_right _ (by omega)).trans hL
  have lp : 2 ≤ L := by nlinarith
  have hh : s*L ≤ N := Nat.le_of_mul_le_mul_left (by unfold L;omega) (by omega : 0 < A)
  have hq : 2*(8*A)^2 ≤ Q := by
    rw [show Q = N/(A*s) from rfl,Nat.le_div_iff_mul_le (by positivity)]
    rw [← mul_assoc,mul_comm _ s]
    exact (Nat.mul_le_mul_left s hL).trans hh
  have qp : 8 ≤ Q := by nlinarith
  have hs' : s ≤ 2^L := by
    have hu : N < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at hu
    have := Nat.mul_le_mul_left s lp
    omega
  have gap : N ≤ (2*A)*(s*Q) := by
    have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < A*s)).mp
      (show N/(A*s) < Q+1 from Nat.lt_succ_self Q)
    linarith only [this,Nat.mul_le_mul_left (A*s) (show 1 ≤ Q by omega)]
  have hq' : L ≤ Q^2 := by
    have hu : 2*A ≤ Q := by nlinarith
    rw [sq]
    refine le_trans ?_ (Nat.mul_le_mul_right Q hu)
    apply Nat.le_of_mul_le_mul_left _ hs
    linarith only [gap,hh]
  have low := packed_ends ha hs' hq hq' (room_budget ha qp (Nat.mul_div_le _ _) h)
  refine (Nat.pow_le_pow_left gap s).trans ?_
  rw [mul_pow,mul_comm ((2*A)^s)]
  refine (Nat.mul_le_mul_right _ low).trans ?_
  rw [mul_assoc,← mul_pow,show 16*A*(2*A) = 32*A^2 by ring]

theorem lower_count {η : ℝ} (hη : 0 < η) (_hη' : η < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N s : ℕ, N₀ ≤ N → 1 ≤ s →
      (s:ℝ) ≤ (1-η)*N/logb 2 N → (c*N)^s ≤ (count length N s : ℝ) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max 16 (10/η))
  have ha : 16 ≤ A := by exact_mod_cast ((le_max_left _ _).trans hA.le : (16:ℝ) ≤ A)
  have he : 10 ≤ A*η := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hA.le)
  refine ⟨1/(32*A^2),by positivity,2^(2*(8*A)^2*A),?_⟩
  intro N s hN hs hh
  have hL := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have l : 1 ≤ Nat.log 2 N := (by positivity : 0 < 2*(8*A)^2*A).trans_le hL
  have ln : (1:ℝ) ≤ Nat.log 2 N := by exact_mod_cast l
  have hx := (log_two (lt_of_lt_of_le (by positivity) hN)).1
  have hu := (le_div_iff₀ (by linarith : 0 < logb 2 N)).mp hh
  have t := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) s)).trans hu
  have nat : A*(s*Nat.log 2 N)+10*N ≤ A*N := by
    have e : (A:ℝ)*(s*(Nat.log 2 N:ℝ))+10*N ≤ A*N := by
      linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) A),
        mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) N)]
    exact_mod_cast e
  rw [div_mul_eq_mul_div,one_mul,div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast lower_nat ha hs hL nat

end ChainLengths
