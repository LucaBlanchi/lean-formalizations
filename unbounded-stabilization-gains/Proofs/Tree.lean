module

public import Proofs.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At depth h the seed dictionary needs only floor(s/A^h) additions.
The gap budget decreases geometrically as one moves toward the seed. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {s Q L A k h X Y : ℕ} {D : Finset ℕ}

theorem size_split (ha : 16 ≤ A) : s < A*(s/A+1) := by
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)

theorem choices_size (ha : 16 ≤ A) (hq : 4*A ≤ Q) (hc : s/A+1 ≤ 2*D.card) :
    s*Q ≤ (D.card*Q-(s-s/A))*(4*A) := by
  have h := (size_split (s:=s) ha).le.trans (Nat.mul_le_mul_left A hc)
  have he : 2*s ≤ D.card*Q := by
    refine le_trans ?_ (Nat.mul_le_mul_left D.card hq)
    linarith
  have := Nat.div_le_self s A
  have hu : D.card*Q ≤ 2*(D.card*Q-(s-s/A)) := by have le := Nat.sub_le s (s/A); generalize D.card*Q = m at he ⊢; omega
  have hu' := Nat.mul_le_mul_left A hu
  linarith only [hu',Nat.mul_le_mul_right Q h]

theorem Ready.grow (ha : 16 ≤ A) (hq : 4*A ≤ Q) (hs : 1 ≤ s)
    (h : Ready A L (Q/2) (s/A) X) :
    Many ((s*Q)^(s-s/A)) ((4*A)^(s-s/A))
      fun Y => Prefix (room A L (Q/2) (s/A)) X Y ∧ Ready A L Q s Y := by
  obtain ⟨D,hc,hd,hav⟩ := h.stock
  have hc' := choices_size ha hq hc
  have hh : s-s/A ≤ D.card*Q := by
    have := Nat.mul_pos hs (show 0 < Q by omega)
    by_contra! hno
    rw [Nat.sub_eq_zero_of_le hno.le,zero_mul] at hc'
    omega
  have hp := phases (k:=D.card*Q-(s-s/A)) (p:=s-s/A) (Q:=Q) hav hd
    (by unfold suffix;omega) h.bound h.odd (Nat.sub_add_cancel hh).le
  refine hp.weaken ?_ (by decide) ?_
  · rw [mul_one,← mul_pow]
    exact Nat.pow_le_pow_left hc' _
  intro Y hy
  have hv : s/A < s := Nat.div_lt_self hs (by omega)
  exact ⟨(hy.safe.resolve_left (by rintro ⟨he,_⟩;omega)).prefix h.odd h.bound,hy.ready ha hs⟩

theorem six_pow (ha : 16 ≤ A) : 6*A ≤ 2^(A-1) := by
  induction A,ha using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    rw [show (a+1)-1=a-1+1 by omega,pow_succ]
    omega

theorem branch_cost (ha : 16 ≤ A) (hq : 4*A ≤ Q) :
    (s*Q)^s ≤ ((s/A*(Q/2))^(s/A) * (s*Q)^(s-s/A))*2^(s-s/A) := by
  let d := s/A
  have h : d ≤ s := Nat.div_le_self _ _
  have aux : (s*Q)^d ≤ (d*(Q/2))^d*2^(s-d) := by
    by_cases hz : d=0
    · simp [hz]
      exact Nat.one_le_two_pow
    have e : s ≤ A*(2*d) := (size_split ha).le.trans
      (Nat.mul_le_mul_left _ (show d+1 ≤ 2*d by omega))
    have step : s*Q ≤ d*(Q/2)*(6*A) := by
      have hh := Nat.mul_le_mul e (show Q ≤ 3*(Q/2) by omega)
      linarith only [hh]
    have hp : (A-1)*d ≤ s-d := by
      have h' : A*d ≤ s := Nat.mul_div_le _ _
      rw [Nat.sub_mul,one_mul]
      omega
    refine (Nat.pow_le_pow_left step d).trans ?_
    rw [mul_pow]
    refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (six_pow ha) _).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hp
  have hh := Nat.mul_le_mul_right ((s*Q)^(s-d)) aux
  rw [← pow_add,Nat.add_sub_cancel' h,mul_right_comm _ (2^(s-d))] at hh
  exact hh

def loss (A L Q h s : ℕ) := 2^((s/A^h)*(L+Q))

theorem tree (ha : 16 ≤ A) (hs : s ≤ 2^L) (hq : 4*A*2^h ≤ Q) :
    Many ((s*Q)^s) ((8*A)^s * loss A L Q h s) (Ready A L Q s) := by
  induction h generalizing s Q with
  | zero =>
    obtain ⟨X,hx⟩ := seed_ready A Q hs
    refine (Many.one hx).weaken ?_ (by decide) (fun _ h => h)
    rw [mul_one,one_mul,loss,pow_zero,Nat.div_one,mul_comm s (L+Q),pow_mul,pow_add]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hs Nat.lt_two_pow_self.le) _
  | succ h ih =>
    by_cases hz : s=0
    · subst s
      simpa [loss] using Many.one (unit_ready A L Q)
    rw [pow_succ,← mul_assoc] at hq
    have hq' := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hq
    have lo := ih ((Nat.div_le_self s A).trans hs) hq'
    have hq'' := (Nat.le_mul_of_pos_right (4*A) (by positivity : 0 < 2^h)).trans hq'
    have hi := lo.branch (next:=fun x y => Prefix (room A L (Q/2) (s/A)) x y ∧
        Ready A L Q s y) (fun _ h => h.grow ha (by omega) (by omega))
      (fun _ _ _ _ _ h h' => h.1.read h'.1) (fun _ _ _ h => h.2)
    refine hi.weaken ?_ (by unfold loss;positivity) (fun _ h => h)
    refine (Nat.mul_le_mul_right _ (branch_cost ha (by omega))).trans ?_
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have hl : loss A L (Q/2) h (s/A) ≤ loss A L Q (h+1) s := by
      rw [loss,loss,Nat.div_div_eq_div_mul,pow_succ' A]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    refine le_trans ?_ (Nat.mul_le_mul_left ((8*A)^s) hl)
    rw [mul_right_comm _ (loss _ _ _ _ _),← mul_assoc,mul_left_comm (2^_),
      ← mul_pow,show 2*(4*A) = 8*A by omega,← pow_add,Nat.add_sub_cancel' (Nat.div_le_self _ _)]

end ChainLengths
