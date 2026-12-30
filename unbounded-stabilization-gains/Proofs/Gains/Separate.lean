module

public import Proofs.Gains.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reserve the low base-four digits for the coordinate indices. This
gives deterministic separation with parameters exponential in the
number of factors. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {I : Finset ℕ} {u v : Coord} {s k K : ℕ} {V : Coord → ℕ}

def index (u : Coord) := 4*u.1 + u.2.val

lemma index_inj : Function.Injective index := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  simp only [index] at h
  exact Prod.ext (show i = j by omega) (Fin.ext (by dsimp;omega))

lemma index_lt (h : u ∈ axes I) (b : I ⊆ range k) : index u < 4*k := by
  have := mem_range.mp (b (mem_axes.mp h))
  unfold index;omega

def packed (V : Coord → ℕ) (k : ℕ) (u : Coord) := 4^(4*k)*V u + 4^index u

lemma digit_unique (h : I ⊆ range k) (f : Coord → ℤ)
    (low : ∀ u, -2 ≤ f u ∧ f u ≤ 2)
    (eq : ∑ u ∈ axes I, f u * (packed V k u:ℤ) = 0) : ∀ u ∈ axes I, f u = 0 := by
  by_contra! p
  let S := (axes I).filter fun u => f u ≠ 0
  have n : S.Nonempty := by
    obtain ⟨i,hi,hu⟩ := p
    exact ⟨_,mem_filter.mpr ⟨hi,hu⟩⟩
  obtain ⟨i,hi,m⟩ := exists_min_image S index n
  obtain ⟨a,d⟩ := mem_filter.mp hi
  have z : (4:ℤ)^(index i+1) ∣ (4:ℤ)^(4*k) := pow_dvd_pow _ (index_lt a h)
  have D : (4:ℤ)^(index i+1) ∣
      ∑ u ∈ (axes I).erase i, f u * (packed V k u:ℤ) := by
    refine dvd_sum fun u hu => ?_
    by_cases ne : f u = 0
    · simp [ne]
    obtain ⟨t,g⟩ := mem_erase.mp hu
    have lt : index i < index u := lt_of_le_of_ne (m _ (mem_filter.mpr ⟨g,ne⟩))
      (fun e => t (index_inj e.symm))
    unfold packed
    push_cast
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left z _) (pow_dvd_pow _ lt)) _
  rw [←add_sum_erase _ _ a] at eq
  have c := (dvd_add_left D).mp (eq.symm ▸ dvd_zero ((4:ℤ)^(index i+1)) :
    (4:ℤ)^(index i+1) ∣ f i * (packed V k i:ℤ) +
      ∑ u ∈ (axes I).erase i, f u * (packed V k u:ℤ))
  unfold packed at c
  push_cast at c
  rw [mul_add,mul_comm (f i) ((4:ℤ)^index i)] at c
  have small := (dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left z (V i:ℤ)) (f i))).mp c
  rw [pow_succ] at small
  have dv : (4:ℤ) ∣ f i := (mul_dvd_mul_iff_left (by positivity : (4:ℤ)^index i ≠ 0)).mp small
  have := low i
  omega

lemma sum_packed (V : Coord → ℕ) (k : ℕ) {A : Label} (sub : A ⊆ axes I) :
    ∑ u ∈ axes I, bit A u * (packed V k u:ℤ) = (total (packed V k) A:ℤ) := by
  simp only [bit,ite_mul,one_mul,zero_mul,←sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp [total]

lemma separated (h : I ⊆ range k) (p : 4*radius s < K) (V : Coord → ℕ) :
    Separated (fun u => K*packed V k u) I s := by
  intro A a D d C c E e l r u
  have mul (A : Label) : total (fun u => K*packed V k u) A = K*total (packed V k) A := by
    rw [total,total,mul_sum]
  simp only [mul,←mul_add] at l r
  have eq : total (packed V k) A + total (packed V k) D =
      total (packed V k) C + total (packed V k) E := by
    rcases lt_trichotomy (total (packed V k) A + total (packed V k) D)
      (total (packed V k) C + total (packed V k) E) with b|b|b
    · have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt b)
      rw [Nat.mul_succ] at this;omega
    · exact b
    have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt b)
    rw [Nat.mul_succ] at this;omega
  by_cases hu : u ∈ axes I
  · have z := digit_unique (V:=V) h
      (fun v => bit A v + bit D v - (bit C v + bit E v)) (by
        intro v
        have := bit_bounds A v
        have := bit_bounds D v
        have := bit_bounds C v
        have := bit_bounds E v
        omega) (by
          simp only [sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,
            sum_packed V k a,sum_packed V k d,sum_packed V k c,sum_packed V k e]
          omega) u hu
    exact sub_eq_zero.mp z
  rw [bit_not (fun t => hu (a t)),bit_not (fun t => hu (d t)),bit_not (fun t => hu (c t)),
    bit_not (fun t => hu (e t))]

end ChainLengths.Gains
