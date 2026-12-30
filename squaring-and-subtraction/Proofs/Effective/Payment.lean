module

public import Proofs.Effective.Formula
public import Proofs.ShiftDigit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Marginal cost after caching a tower and its difference from a smaller tower.
One borrow suffices at each step of Horner evaluation. -/
@[expose] public noncomputable section
namespace AMC.Effective
open Finset Polynomial Simulation

def Pay (S : Set ℕ) (n b : ℕ) :=
  ∀ r T, Bag r T → S ⊆ T → ∃ j U, Bag j U ∧ T ⊆ U ∧ n ∈ U ∧ j ≤ r+b

variable {S T : Set ℕ} {a b x y z n d V : ℕ}

lemma Pay.old (h : x ∈ S) : Pay S x 0 :=
  fun r T bag sub => ⟨r,T,bag,Set.Subset.rfl,sub h,by omega⟩

lemma Pay.more (h : Pay S x a) (l : a ≤ b) : Pay S x b := by
  intro r T bag sub
  obtain ⟨j,U,hj,ss,mem,le⟩ := h r T bag sub
  exact ⟨j,U,hj,ss,mem,by omega⟩

lemma Pay.extend (h : Pay S x a) (l : S ⊆ T) : Pay T x a :=
  fun r U bag sub => h r U bag (l.trans sub)

lemma Pay.op (h : Pay S x a) (u : Pay S y b) (e : z=x+y ∨ z=x*y) :
    Pay S z (a+b+1) := by
  intro r T bag sub
  obtain ⟨i,U,bu,l,m,bi⟩ := h r T bag sub
  obtain ⟨j,W,bw,k,n,bj⟩ := u i U bu (sub.trans l)
  exact ⟨j+1,insert z W,bw.new (k m) n z e,fun _ e => .inr (k (l e)),.inl rfl,by omega⟩

lemma Pay.add (h : Pay S x a) (u : Pay S y b) : Pay S (x+y) (a+b+1) := h.op u (.inl rfl)
lemma Pay.mul (h : Pay S x a) (u : Pay S y b) : Pay S (x*y) (a+b+1) := h.op u (.inr rfl)

lemma Pay.binary (ht : Table 2 1 S) (hx : x < 2^a) : Pay S x (a*3) := by
  intro r T bag sub
  obtain ⟨W,l,h,m⟩ := add_binary bag (ht.sub sub) hx
  exact ⟨_,W,h,l,m,le_rfl⟩

def Digit (S : Set ℕ) (V b : ℕ) (c : ℤ) :=
  ∀ e : ℕ, e ≤ 1 → - (V:ℤ) ≤ c-e ∧ c-e < V ∧
    Pay S (c-e).toNat b ∧ Pay S ((V:ℤ)+(c-e)).toNat b

lemma horner {p : ℤ[X]} (deg : p.natDegree ≤ d) (base : 0 < V) (big : V ≤ x)
    (hx : x ∈ S) (hg : x-V ∈ S)
    (digits : ∀ i, Digit S V b (p.coeff i))
    (e : ℕ) (he : e ≤ 1) (pos : 0 ≤ p.eval (x:ℤ)-e) :
    Pay S (p.eval (x:ℤ)-e).toNat ((d+1)*(b+3)) := by
  have lemma0 (P : ℤ[X]) : P.eval (x:ℤ) = P.coeff 0 + x*P.divX.eval (x:ℤ) := by
    conv_lhs => rw [← X_mul_divX_add P]
    rw [eval_add,eval_mul,eval_C,eval_X,add_comm]
  induction d generalizing p e with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg),eval_C]
    exact ((digits 0 e he).2.2.1).more (by omega)
  | succ d ih =>
    have dg : p.divX.natDegree ≤ d := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [coeff_divX];exact coeff_eq_zero_of_natDegree_lt (by omega)
    have dt (i : ℕ) : Digit S V b (p.divX.coeff i) := by rw [coeff_divX];exact digits _
    obtain ⟨l,u,t,g⟩ := digits 0 e he
    rw [lemma0] at pos ⊢
    let y := p.divX.eval (x:ℤ)
    have xp : (0:ℤ) < x := by omega
    have n : 0 ≤ y := by
      by_contra! h
      have hy : y ≤ -1 := by omega
      change 0 ≤ p.coeff 0 + x*y - e at pos
      linarith [mul_le_mul_of_nonneg_left hy xp.le]
    rw [Nat.succ_mul]
    by_cases nn : 0 ≤ p.coeff 0-(e:ℤ)
    · have h := ih dg dt 0 (by decide) (by simpa using n)
      have z := t.add ((Pay.old hx).mul h)
      have eq : (p.coeff 0+(x:ℤ)*y-e).toNat = (p.coeff 0-e).toNat+x*(y-(↑(0:ℕ):ℤ)).toNat := by
        apply Nat.cast_injective (R:=ℤ)
        rw [Int.toNat_of_nonneg pos,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg nn,
          Int.toNat_of_nonneg (by simpa using n)]
        push_cast;ring
      change Pay S (p.coeff 0+(x:ℤ)*y-e).toNat _
      rw [eq]
      exact z.more (by omega)
    have py : 0 ≤ y-(↑(1:ℕ):ℤ) := by
      change 0 ≤ p.coeff 0 + x*y - e at pos
      by_contra! h
      rw [show y = 0 by omega,mul_zero] at pos;omega
    have h := ih dg dt 1 le_rfl py
    have z := ((Pay.old hg).add g).add ((Pay.old hx).mul h)
    have eq : (p.coeff 0+(x:ℤ)*y-e).toNat =
        (x-V)+((V:ℤ)+(p.coeff 0-e)).toNat+x*(y-(↑(1:ℕ):ℤ)).toNat := by
      apply Nat.cast_injective (R:=ℤ)
      rw [Int.toNat_of_nonneg pos,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
        Nat.cast_sub big,Int.toNat_of_nonneg (by omega : 0 ≤ (V:ℤ)+(p.coeff 0-e)),
        Int.toNat_of_nonneg py]
      push_cast;ring
    change Pay S (p.coeff 0+(x:ℤ)*y-e).toNat _
    rw [eq]
    exact z.more (by omega)

end AMC.Effective
