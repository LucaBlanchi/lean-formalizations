module

public import Proofs.Gains.Product
import Mathlib.Tactic.Ring

/-! Expansion of the explicit eight-bit factor and of arbitrary products. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {i : ℕ} {P : Coord → ℕ} {S : Pattern} {I : Finset ℕ} {A : Label}

def Cone (P : Coord → ℕ) (i : ℕ) :=
  0 < P (i,0) ∧ P (i,0) < P (i,1) ∧ P (i,0)+P (i,1) < P (i,2) ∧ P (i,1)+P (i,2) < P (i,3)

abbrev Data := ℕ × ℕ × ℕ × ℕ

def param (P : Coord → ℕ) (i : ℕ) : Data :=
  (P (i,0)-1,P (i,1)-1,P (i,2)+1-(P (i,0)+P (i,1)),P (i,3)+1-(P (i,1)+P (i,2)))

def height (P : Coord → ℕ) (i : ℕ) := P (i,0)+P (i,3)-1
def power (P : Coord → ℕ) (i : ℕ) (S : Pattern) := height P i + pairBit S - ∑ j ∈ S, P (i,j)
def num (P : Coord → ℕ) (I : Finset ℕ) := ∏ i ∈ I, value (param P i)
def base (P : Coord → ℕ) (I : Finset ℕ) := ∑ i ∈ I, height P i
def delay (P : Coord → ℕ) (I : Finset ℕ) := ∑ i ∈ I, (P (i,2) - P (i,0))

lemma Cone.bits_eq (h : Cone P i) : bits (param P i) = height P i := by
  unfold bits param height
  unfold Cone at h
  dsimp;omega

lemma Cone.lag_eq (h : Cone P i) : lag (param P i) = P (i,2)-P (i,0) := by
  unfold lag param
  unfold Cone at h
  dsimp;omega

lemma Cone.fits (h : Cone P i) (s : S ∈ patterns) :
    ∑ j ∈ S, P (i,j) ≤ height P i + pairBit S := by
  simp only [patterns,mem_insert,mem_singleton] at s
  unfold Cone at h
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [pairBit,height] <;> omega

lemma sum_patterns (f : Pattern → ℕ) :
    ∑ S ∈ patterns, f S = f ∅ + (f {0} + (f {1} + (f {2} + (f {3} +
      (f {0,1} + (f {1,2} + f {0,3})))))) := by
  unfold patterns
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]

lemma Cone.expand (h : Cone P i) :
    value (param P i) = ∑ S ∈ patterns, 2^power P i S := by
  let p := (param P i).1
  let q := (param P i).2.1
  let r := (param P i).2.2.1
  let t := (param P i).2.2.2
  have t₀ : P (i,0) = p+1 := by unfold p param;unfold Cone at h;dsimp;omega
  have t₁ : P (i,1) = q+1 := by unfold q param;unfold Cone at h;dsimp;omega
  have t₂ : P (i,2) = p+q+r+1 := by unfold r param;unfold Cone at h;dsimp;omega
  have t₃ : P (i,3) = p+2*q+r+t+1 := by unfold t param;unfold Cone at h;dsimp;omega
  change factor p q r t = _
  have e0 : power P i ∅ = 2*p+2*q+r+t+1 := by simp [power,height,pairBit,t₀,t₃];omega
  have e1 : power P i {0} = p+2*q+r+t := by simp [power,height,pairBit,t₀,t₃]
  have e2 : power P i {1} = 2*p+q+r+t := by simp [power,height,pairBit,t₀,t₁,t₃];omega
  have e3 : power P i {2} = p+q+t := by simp [power,height,pairBit,t₀,t₂,t₃];omega
  have e4 : power P i {3} = p := by simp [power,height,pairBit,t₀,t₃];omega
  have e5 : power P i {0,1} = p+q+r+t := by simp [power,height,pairBit,t₀,t₁,t₃];omega
  have e6 : power P i {1,2} = p+t := by simp [power,height,pairBit,t₀,t₁,t₂,t₃];omega
  have e7 : power P i {0,3} = 0 := by simp [power,height,pairBit,t₀,t₃]
  rw [sum_patterns,e0,e1,e2,e3,e4,e5,e6,e7]
  simp only [factor,two_mul,pow_add];ring

lemma product_digits (h : ∀ i ∈ I, Cone P i) :
    (∀ A ∈ all I, total P A ≤ base P I + bonus I A) ∧
    num P I = ∑ A ∈ all I, 2^(base P I + bonus I A - total P A) := by
  induction I using Finset.induction_on with
  | empty => simp [all_empty,num,base]
  | @insert i I l ih =>
    have g := h i (mem_insert_self _ _)
    obtain ⟨le,eq⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [split_all l]
    have b : base P (insert i I) = height P i + base P I := sum_insert l
    constructor
    · intro A hA
      obtain ⟨⟨S,E⟩,m,rfl⟩ := mem_image.mp hA
      obtain ⟨t,a⟩ := mem_product.mp m
      change S ∈ patterns at t
      change E ∈ all I at a
      unfold join;dsimp
      rw [split_total l a,split_bonus l a,b]
      have := g.fits t
      have := le E a
      omega
    rw [show num P (insert i I) = value (param P i) * num P I from prod_insert l,
      g.expand,eq,sum_image (join_inj l),sum_product,sum_mul]
    refine sum_congr rfl fun S t => ?_
    rw [mul_sum]
    refine sum_congr rfl fun A a => ?_
    unfold join;dsimp
    rw [split_total l a,split_bonus l a,b,←pow_add]
    congr 1
    unfold power
    have := g.fits t
    have := le A a
    omega

end ChainLengths.Gains
