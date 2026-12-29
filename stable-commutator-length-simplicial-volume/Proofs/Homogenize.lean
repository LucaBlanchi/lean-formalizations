module
public import Proofs.Chains
public import Proofs.Extension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Two
open Function Classical Set

open scoped commutatorElement

variable {G : Type} [Group G] {d : ℝ} {q : G → ℝ}

def Bound (q : G → ℝ) (d : ℝ) := ∀ x y, |q x + q y - q (x*y)| ≤ d

theorem iterated (h : Bound q d) (hd : 0 ≤ d) (x : G) (n : ℕ) (hn : 0 < n) :
    |q (x^n) - n*q x| ≤ n*d := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [hd]
    | succ k =>
      have hh := abs_le.mp (ih (Nat.succ_pos k))
      have ht := abs_le.mp (h (x^(k+1)) x)
      rw [pow_succ,Nat.cast_succ,abs_le]
      constructor <;> linarith

theorem envelope (h : Bound q d) (hd : 0 ≤ d) (x : G) :
    ∃ r : ℝ, ∀ n : ℕ, 0 < n → |q (x^n)-n*r| ≤ d := by
  let S := (fun n : ℕ => (q (x^n)+d)/n) '' Ioi 0
  have cmp (m : ℕ) (hm : 0 < m) : (q (x^m)-d)/m ∈ lowerBounds S := by
    rintro _ ⟨n,hn,rfl⟩
    change 0 < n at hn
    have hu := (abs_le.mp (iterated h hd (x^m) n hn)).1
    have hv := (abs_le.mp (iterated h hd (x^n) m hm)).2
    rw [← pow_mul,mul_comm m n,pow_mul] at hu
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have ne : S.Nonempty := ⟨_,1,by exact Nat.one_pos,rfl⟩
  refine ⟨sInf S,fun n hn => ?_⟩
  have h1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (le_csInf ne (fun _ hx => cmp n hn hx))
  have h2 := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp
    (csInf_le ⟨_,cmp 1 Nat.one_pos⟩ (show (q (x^n)+d)/n ∈ S from ⟨n,hn,rfl⟩))
  rw [abs_le]
  constructor <;> linarith

theorem equal {x y C : ℝ} (h : ∀ n : ℕ, 0 < n → |n*x-n*y| ≤ C) : x=y := by
  by_contra e
  have pos := abs_pos.mpr (sub_ne_zero.mpr e)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C/|x-y|))
  have hh := h n (by exact_mod_cast (max_lt_iff.mp hn).1)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact not_lt.mpr hh ((div_lt_iff₀ pos).mp (max_lt_iff.mp hn).2)

structure Homog (p : G → ℝ) : Prop where
  power : ∀ x (n : ℤ), p (x^n) = n*p x
  conj : ∀ g x, p (g*x*g⁻¹) = p x

theorem homogenize (h : Bound q d) (hd : 0 ≤ d) (h0 : q 1=0) :
    ∃ p : G → ℝ, Homog p ∧ Bound p (4*d) ∧
      ∀ x, (∀ n : ℕ, q (x^n)=n*q x) → p x=q x := by
  choose p hp using envelope h hd
  have close (x : G) : |q x-p x| ≤ d := by simpa using hp x 1 Nat.one_pos
  have hpow (x : G) (m : ℕ) : p (x^m) = m*p x := by
    by_cases hm : m=0
    · subst m
      simp only [pow_zero,Nat.cast_zero,zero_mul]
      apply equal (C:=d)
      intro n hn
      simpa [h0] using hp (1:G) n hn
    apply equal (C:=2*d)
    intro n hn
    have h1 := abs_le.mp (hp (x^m) n hn)
    have h2 := abs_le.mp (hp x (m*n) (Nat.mul_pos (Nat.pos_of_ne_zero hm) hn))
    rw [pow_mul,Nat.cast_mul] at h2
    rw [abs_le];constructor <;> linarith
  have hinv (x : G) : p x⁻¹ = -p x := by
    apply equal (C:=3*d)
    intro n hn
    have h1 := abs_le.mp (hp x n hn)
    have h2 := abs_le.mp (hp x⁻¹ n hn)
    have h3 := abs_le.mp (h (x^n) (x⁻¹^n))
    rw [inv_pow,mul_inv_cancel,h0] at h3
    rw [inv_pow] at h2
    rw [abs_le];constructor <;> linarith
  refine ⟨p,⟨?_,?_⟩,?_,?_⟩
  · intro x n
    cases n with
    | ofNat m => simpa using hpow x m
    | negSucc m => simp [hinv,hpow];ring
  · intro g x
    apply equal (C:=5*d)
    intro n hn
    have h1 := abs_le.mp (hp (g*x*g⁻¹) n hn)
    rw [show (g*x*g⁻¹)^n=g*x^n*g⁻¹ from map_pow (MulAut.conj g) x n |>.symm] at h1
    have h2 := abs_le.mp (hp x n hn)
    have h3 := abs_le.mp (h g (x^n))
    have h4 := abs_le.mp (h (g*x^n) g⁻¹)
    have h5 := abs_le.mp (h g g⁻¹)
    rw [mul_inv_cancel,h0] at h5
    rw [abs_le];constructor <;> linarith
  · intro x y
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (close x),abs_le.mp (close y),abs_le.mp (close (x*y)),
      abs_le.mp (h x y)]
  · intro x he
    apply equal (C:=d)
    intro n hn
    rw [abs_sub_comm,← he];exact hp x n hn

theorem Homog.npow {p : G → ℝ} (h : Homog p) (x : G) (n : ℕ) : p (x^n)=n*p x := by
  simpa using h.power x (n:ℤ)

theorem Homog.inv {p : G → ℝ} (h : Homog p) (x : G) : p x⁻¹ = -p x := by
  simpa using h.power x (-1)

theorem cube (a b : G) :
    ∃ u v : G, (a*b)^3 = a^3 * b^3 * ⁅u,v⁆ := by
  refine ⟨b⁻¹*(b⁻¹*(b⁻¹*a⁻¹))*b,b⁻¹*(a⁻¹*b)*b,?_⟩
  rw [commutatorElement_def]
  group
  simp [pow_succ,mul_assoc]

theorem sharp {p : G → ℝ} (hp : Homog p) (bd : Bound p (4*d))
    (hc : ∀ a b : G, |p ⁅a,b⁆| ≤ d) : Bound p d := by
  let S : Set ℝ := {r | ∃ x y, r = |p x+p y-p (x*y)|}
  have he (x y : G) : |p x+p y-p (x*y)| ≤ sSup S :=
    le_csSup (show BddAbove S from ⟨4*d,by rintro _ ⟨x,y,rfl⟩;exact bd x y⟩) (show _ ∈ S from ⟨x,y,rfl⟩)
  have ht : sSup S ≤ (2*sSup S+d)/3 := by
    apply csSup_le (show S.Nonempty from ⟨_,1,1,rfl⟩)
    rintro _ ⟨x,y,rfl⟩
    obtain ⟨u,v,e⟩ := cube x y
    have h1 := abs_le.mp (he (x^3) (y^3))
    have h2 := abs_le.mp (he (x^3*y^3) ⁅u,v⁆)
    rw [← e,hp.npow] at h2
    rw [hp.npow,hp.npow] at h1
    norm_num at h1 h2
    rw [abs_le];constructor <;> linarith [abs_le.mp (hc u v)]
  exact fun x y => (he x y).trans (by linarith)

end DiagonalAmalgam.Two
end
