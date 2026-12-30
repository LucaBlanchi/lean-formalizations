module

public import Proofs.Toll

@[expose] public noncomputable section

namespace Cheeger.Speed.Street
open Multiplicative Classical

abbrev Bit := Multiplicative (ZMod 2)
def on : Bit := ofAdd 1
lemma on_ne : on ≠ 1 := by decide
@[simp] lemma on_sq : on * on = 1 := by decide
lemma bit (b : Bit) : b = 1 ∨ b = on := by
  change toAdd b = (0:ZMod 2) ∨ toAdd b = 1
  generalize toAdd b = c
  fin_cases c
  · exact .inl rfl
  exact .inr rfl

abbrev Dial := Bit ≀ᵣ Bit
def A : Dial := ⟨1,on⟩
def B : Dial := ⟨fun i => if i = 1 then on else 1,1⟩
def xor (p : Dial) : Bit := p.left 1 * p.left on
def cbit (p : Dial) := p.right
def lbit (p : Dial) := p.left 1
def rbit (p : Dial) := p.left on

lemma dial_ext {p q : Dial} (c : cbit p = cbit q) (l : lbit p = lbit q)
    (r : rbit p = rbit q) : p = q := by
  refine RegularWreathProduct.ext ?_ c
  funext b
  rcases bit b with rfl|rfl
  · exact l
  exact r

@[simp] lemma cbit_A (p : Dial) : cbit (p*A) = cbit p * on := rfl
@[simp] lemma lbit_A (p : Dial) : lbit (p*A) = lbit p := mul_one _
@[simp] lemma rbit_A (p : Dial) : rbit (p*A) = rbit p := mul_one _
@[simp] lemma cbit_B (p : Dial) : cbit (p*B) = cbit p := mul_one _
@[simp] lemma lbit_B (p : Dial) : lbit (p*B) = if cbit p = 1 then lbit p * on else lbit p := by
  simp [lbit,cbit,B,mul_ite]; split <;> simp_all
@[simp] lemma rbit_B (p : Dial) : rbit (p*B) = if cbit p = 1 then rbit p else rbit p * on := by
  rcases bit p.right with h|h <;> simp [rbit,cbit,B,h,on_ne]
@[simp] lemma A_sq : A*A = 1 := by apply dial_ext <;> decide
@[simp] lemma B_sq : B*B = 1 := by apply dial_ext <;> decide

lemma xor_A (p : Dial) : xor (p*A) = xor p := by simp [xor,A]
lemma xor_B (p : Dial) : xor (p*B) = xor p * on := by
  change lbit (p*B) * rbit (p*B) = lbit p * rbit p * on
  rw [lbit_B,rbit_B]
  split <;> ac_rfl

/-- Distance on the eight arcs of the dihedral double cover, with
initial point h in the interval [0,N] and moving coordinate t. -/
def dialDist (N h : ℤ) (p : Dial) (t : ℤ) : ℤ :=
  if cbit p = 1 then
    if lbit p = 1 then
      if rbit p = 1 then |t-h| else 2*N+t+h
    else
      if rbit p = 1 then 2*N-t-h else 4*N-|t-h|
  else
    if lbit p = 1 then
      if rbit p = 1 then t+h else 2*N-t+h
    else
      if rbit p = 1 then 2*N+t-h else 4*N-t-h

@[simp] lemma dial_start (N h : ℤ) : dialDist N h 1 h = 0 := by
  simp [dialDist,cbit,lbit,rbit]

lemma dial_A (N h : ℤ) (p : Dial) (lo : 0 ≤ h) :
    dialDist N h (p*A) 0 = dialDist N h p 0 := by
  rcases bit (cbit p) with i|i <;> simp [dialDist,i,on_ne,abs_of_nonneg lo]

lemma dial_B (N h : ℤ) (p : Dial) (hi : h ≤ N) :
    dialDist N h (p*B) N = dialDist N h p N := by
  rcases bit (lbit p) with i|i <;> rcases bit (rbit p) with j|j <;>
    by_cases c : cbit p = 1 <;> simp [dialDist,c,i,j,on_ne,abs_of_nonneg (sub_nonneg.mpr hi)] <;> ring

lemma dial_lipschitz (N h : ℤ) (p : Dial) (t u : ℤ) :
    dialDist N h p t - dialDist N h p u ≤ |t-u| := by
  have := abs_sub_abs_le_abs_sub (u-h) (t-h)
  rw [sub_sub_sub_cancel_right,abs_sub_comm u t] at this
  have h₁ := abs_sub_abs_le_abs_sub (t-h) (u-h)
  rw [sub_sub_sub_cancel_right] at h₁
  unfold dialDist
  split_ifs <;> linarith [le_abs_self (t-u),neg_le_abs (t-u)]

lemma dial_end {p : Dial} (c : cbit p = 1) (e : xor p = 1) (ne : p ≠ 1) (N h : ℤ) :
    dialDist N h p h = 4*N := by
  change lbit p * rbit p = 1 at e
  rcases bit (lbit p) with i|i <;> rcases bit (rbit p) with j|j
  · exact (ne (dial_ext c i j)).elim
  · simp [i,j,on_ne] at e
  · simp [i,j,on_ne] at e
  simp [dialDist,i,j,c,on_ne]

end Cheeger.Speed.Street
