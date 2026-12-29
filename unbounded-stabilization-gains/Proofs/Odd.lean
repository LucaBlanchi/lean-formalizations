module

public import Proofs.Typical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary separation lemmas for odd words. The upper bits recover the
input word at the start of a phase, the low bits decode the last addition. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {X Y Z W V R Q H I x y g h d e t u i j s r N : ℕ}

theorem odd_positive (hx : Odd x) : 0 < x := by rw [Nat.odd_iff] at hx;omega

theorem odd_shift (hx : Odd x) (hy : Odd y) (he : 2^g*x = 2^h*y) : g = h ∧ x = y := by
  induction g generalizing h with
  | zero =>
    cases h with
    | zero => simp_all
    | succ h =>
      rw [pow_zero,one_mul,pow_succ',mul_assoc] at he
      rw [Nat.odd_iff] at hx
      omega
  | succ g ih =>
    cases h with
    | zero =>
      rw [pow_zero,one_mul,pow_succ',mul_assoc] at he
      rw [Nat.odd_iff] at hy
      omega
    | succ h =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at he
      obtain ⟨eq,e⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)
      exact ⟨congrArg Nat.succ eq,e⟩

theorem odd_gap_lt (hx : Odd x) (hg : g < R) (hh : g < h)
    (he : 2^g*x ≡ 2^h*y [MOD 2^R]) : False := by
  have hd : 2^(g+1) ∣ 2^h*y := dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hh) _
  have ht := (he.dvd_iff (Nat.pow_dvd_pow _ hg)).mpr hd
  rw [pow_succ] at ht
  exact hx.not_two_dvd_nat ((Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^g)) ht)

theorem shifted (hg : R ≤ g) : 2^g*x + H ≡ H [MOD 2^R] :=
  Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ hg) Nat.ModEq.modulus_mul_add

theorem block_odd (hg : 0 < g) (ho : Odd H) : Odd (2^g*x+H) := by
  rw [Nat.odd_iff] at ho ⊢
  exact Eq.trans (shifted (R:=1) hg) ho

structure Prefix (V X Y : ℕ) : Prop where
  odd : Odd X
  bound : X < 2^V
  bits : ∃ d t : ℕ, Y = 2^d*X + t ∧ 2^V*t < 2^d

theorem Prefix.read (h : Prefix V X Y) (h' : Prefix V Z Y) : X = Z := by
  obtain ⟨d,t,ht,hdt⟩ := h.bits
  obtain ⟨e,u,hu,heu⟩ := h'.bits
  have aux {a k l : ℕ} (e1 : Y = 2^a*k+l) (e2 : 2^V*l < 2^a)
      (e3 : k < 2^V) : Y < 2^V*2^a := by
    have := Nat.mul_le_mul_right (2^a) e3
    rw [Nat.succ_mul] at this
    have hl := (Nat.le_mul_of_pos_left l (by positivity : 0 < 2^V)).trans_lt e2
    rw [e1,mul_comm (2^a)]
    omega
  have hh (a k l : ℕ) (e1 : Y = 2^a*k+l) (e2 : 2^V*l < 2^a) (hp : 0 < k) : 2^V*l < Y :=
    e2.trans_le (by rw [e1]; exact (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_right _ _))
  have dl : t < 2^e := Nat.lt_of_mul_lt_mul_left
    ((hh d X t ht hdt (odd_positive h.odd)).trans (aux hu heu h'.bound))
  have el : u < 2^d := Nat.lt_of_mul_lt_mul_left
    ((hh e Z u hu heu (odd_positive h'.odd)).trans (aux ht hdt h.bound))
  have tt : t = u := by
    rcases le_total d e with l|l
    · have eq := (shifted (x:=X) (H:=t) (le_refl d)).symm.trans
        ((show _ ≡ _ [MOD 2^d] from congrArg (· % 2^d) (ht.symm.trans hu)).trans (shifted l))
      unfold Nat.ModEq at eq
      rw [Nat.mod_eq_of_lt ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^V)).trans_lt hdt),
        Nat.mod_eq_of_lt el] at eq
      exact eq
    have eq := (shifted (x:=Z) (H:=u) (le_refl e)).symm.trans
      ((show _ ≡ _ [MOD 2^e] from congrArg (· % 2^e) (hu.symm.trans ht)).trans (shifted l))
    unfold Nat.ModEq at eq
    rw [Nat.mod_eq_of_lt ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^V)).trans_lt heu),
      Nat.mod_eq_of_lt dl] at eq
    exact eq.symm
  subst u
  exact (odd_shift h.odd h'.odd (Nat.add_right_cancel (ht.symm.trans hu))).2

def Available (s Y : ℕ) (D : Finset ℕ) : Prop :=
  ∃ a r, Chain a r ∧ r ≤ Nat.log 2 Y + s ∧ a r = Y ∧
    ∀ x ∈ D, ∃ i ≤ r, a i = x

theorem Available.mono {D E : Finset ℕ} (h : Available s Y D) (hs : s ≤ r) (he : E ⊆ D) :
    Available r Y E := by
  obtain ⟨a,l,hc,hl,hy,hd⟩ := h
  exact ⟨a,l,hc,by omega,hy,fun x hx => hd x (he hx)⟩

theorem Available.block {D : Finset ℕ} (h : Available s Y D) (hy : 0 < Y) (hi : H ∈ D) (g : ℕ) :
    Available (s+1) (2^g*Y+H) (insert (2^g*Y+H) D) := by
  obtain ⟨a,r,hc,hr,he,hd⟩ := h
  obtain ⟨i,hi,hi'⟩ := hd _ hi
  obtain ⟨b,hb,eb,be⟩ := hc.doubles g
  obtain ⟨c,hc',ec,ce⟩ := hb.append le_rfl (hi.trans (Nat.le_add_right _ _))
  rw [be,he,eb i (by omega),hi'] at ce
  refine ⟨c,r+g+1,hc',?_,ce,?_⟩
  · have hh : g+Nat.log 2 Y ≤ Nat.log 2 (2^g*Y+H) := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hy.ne')).trans (Nat.le_add_right _ _)
    omega
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨_,le_rfl,ce⟩
  obtain ⟨j,hj,hje⟩ := hd _ hx
  exact ⟨j,by omega,by rw [ec _ (by omega),eb _ (by omega),hje]⟩

theorem Available.pad {D : Finset ℕ} (h : Available s Y D) (hy : 0 < Y) (hu : Y < 2^(N+1)) :
    let n := 2^(N-Nat.log 2 Y)*Y
    2^N ≤ n ∧ n < 2^(N+1) ∧ length n ≤ N+s := by
  intro n
  have hl := Nat.log_lt_of_lt_pow hy.ne' hu
  obtain ⟨a,r,hc,hr,he,_⟩ := h
  have hr' : Reaches Y r := ⟨a,hc,he⟩
  refine ⟨?_,?_,(hr'.doubles (N-Nat.log 2 Y)).le.trans (by omega)⟩
  · have hh := Nat.mul_le_mul_left (2^(N-Nat.log 2 Y)) (Nat.pow_log_le_self 2 hy.ne')
    rw [← pow_add,Nat.sub_add_cancel (by omega)] at hh
    exact hh
  have hh := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y)
    (by positivity : 0 < 2^(N-Nat.log 2 Y))
  rw [← pow_add,show N-Nat.log 2 Y+(Nat.log 2 Y).succ = N+1 by omega] at hh
  exact hh

end ChainLengths
