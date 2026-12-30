module

public import Proofs.BinaryTriangular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}

abbrev Word := ℕ → ℤ

def wave (T : Mat ι) (n : ℕ) (a : Word) :=
  ∑ j ∈ range n, (a j:ℂ) • T^j

def dot (a b : Word) (i j : ℕ) := a i*a j + b i*b j

def corr (n : ℕ) (a b : Word) (d : ℕ) :=
  ∑ i ∈ range (n-d), dot a b i (i+d)

def terms (T : Mat ι) (a b : Word) (i j : ℕ) :=
  (dot a b i j:ℂ) • (T^i*(T^j)ᴴ)

theorem wave_square (T : Mat ι) (a b : Word) (n : ℕ) :
    wave T n a * (wave T n a)ᴴ + wave T n b * (wave T n b)ᴴ =
      ∑ i ∈ range n, ∑ j ∈ range n, terms T a b i j := by
  unfold wave
  rw [Matrix.sum_mul, Matrix.sum_mul (range n) (fun i => (b i:ℂ) • T^i)]
  simp only [conjTranspose_sum,conjTranspose_smul,star_intCast,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←sum_add_distrib,
    ←add_smul,terms,dot,Int.cast_add,Int.cast_mul,mul_comm]

theorem cancel_powers (T : Mat ι) (ht : T*Tᴴ=1) (n : ℕ) : T^n*(T^n)ᴴ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc _ T,ht,Matrix.mul_one,ih]

theorem wave_tri (T : Mat ι) (ht : T*Tᴴ=1) (a b : Word) (n : ℕ)
    (hc : ∀ d ∈ range n, 0<d → corr n a b d=0) :
    tri n (terms T a b) = ∑ i ∈ range n, terms T a b i i := by
  by_cases hn : n=0
  · subst n;simp [tri]
  rw [tri,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.pos_of_ne_zero hn))]
  · simp
  intro d hd hne
  have he (i : ℕ) : terms T a b i (i+d) = (dot a b i (i+d):ℂ) • (T^d)ᴴ := by
    rw [terms,add_comm i d,pow_add,conjTranspose_mul,←Matrix.mul_assoc,cancel_powers T ht,
      Matrix.one_mul]
  simp_rw [he]
  rw [←sum_smul,←Int.cast_sum,←corr,hc d hd (Nat.pos_of_ne_zero hne),Int.cast_zero,zero_smul]

theorem wave_orth (T : Mat ι) (ht : T*Tᴴ=1) (a b : Word) (n : ℕ)
    (hc : ∀ d ∈ range n, 0<d → corr n a b d=0)
    (h0 : ∀ i ∈ range n, dot a b i i=1) :
    wave T n a * (wave T n a)ᴴ + wave T n b * (wave T n b)ᴴ =
      (n:ℂ) • (1:Mat ι) := by
  have he := wave_tri T ht a b n hc
  have hd : (∑ i ∈ range n, terms T a b i i) = (n:ℂ) • (1:Mat ι) := by
    rw [sum_congr rfl fun i hi => show terms T a b i i = (1:Mat ι) by
      rw [terms,h0 i hi,Int.cast_one,one_smul,cancel_powers T ht]]
    rw [sum_const,card_range,Nat.cast_smul_eq_nsmul]
  rw [hd] at he
  have he' := congrArg Matrix.conjTranspose he
  have hs (i j) : (terms T a b i j)ᴴ = terms T a b j i := by
    simp [terms,dot,mul_comm]
  simp only [tri,conjTranspose_sum,hs,conjTranspose_smul,star_natCast,conjTranspose_one] at he'
  have hh := square_split n (terms T a b)
  rw [hd,he,tri,he'] at hh
  rw [wave_square]
  exact add_right_cancel hh

end Binary

end ManovaMoments
