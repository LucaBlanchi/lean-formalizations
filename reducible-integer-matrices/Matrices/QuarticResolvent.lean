module

public import Matrices.QuarticVieta
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

namespace Matrices.Quartic
open Polynomial Module Matrix
noncomputable section

def Paired (b c d : ℤ) : Prop := ∃ y : ℤ, (b-y)*(4*d-y^2) = c^2
def P (b d : ℤ) := -36*d-3*b^2
def Q (b c d : ℤ) := -8*b^3-2*b*P b d-27*c^2
def resolvent (b c d : ℤ) : ℤ[X] :=
  X^3 + (C (-b)*X^2 + C (-4*d)*X + C (4*b*d-c^2))

theorem resolvent_low (b c d : ℤ) :
    (C (-b)*X^2 + C (-4*d)*X + C (4*b*d-c^2)).natDegree ≤ 2 := by
  compute_degree!

theorem resolvent_monic (b c d : ℤ) : (resolvent b c d).Monic := by
  apply monic_X_pow_add
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (resolvent_low b c d)))

theorem resolvent_degree (b c d : ℤ) : (resolvent b c d).natDegree = 3 := by
  rw [resolvent,natDegree_add_eq_left_of_natDegree_lt] <;> simp only [natDegree_X_pow]
  have h := resolvent_low b c d ; omega

variable {K : Type*} [Field K] [CharZero K]

def pairing (a : Fin 4 → K) : Fin 3 → K :=
  ![a 0*a 1+a 2*a 3,a 0*a 2+a 1*a 3,a 0*a 3+a 1*a 2]

omit [CharZero K] in
theorem pair_diff (a : Fin 4 → K) :
    pairing a 0 - pairing a 1 = (a 0-a 3)*(a 1-a 2) ∧
    pairing a 0 - pairing a 2 = (a 0-a 2)*(a 1-a 3) ∧
    pairing a 1 - pairing a 2 = (a 0-a 1)*(a 2-a 3) := by
  simp [pairing]
  constructor
  · ring
  · constructor <;> ring

omit [CharZero K] in
theorem pairing_injective {a : Fin 4 → K} (hi : Function.Injective a) :
    Function.Injective (pairing a) := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_diff a
  have hn {i j k l : Fin 4} (h : i ≠ j) (h' : k ≠ l) :
      (a i-a j)*(a k-a l) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hi.ne h)) (sub_ne_zero.mpr (hi.ne h'))
  have h01 : pairing a 0 ≠ pairing a 1 :=
    sub_ne_zero.mp (h₁ ▸ hn (by decide) (by decide))
  have h02 : pairing a 0 ≠ pairing a 2 :=
    sub_ne_zero.mp (h₂ ▸ hn (by decide) (by decide))
  have h12 : pairing a 1 ≠ pairing a 2 :=
    sub_ne_zero.mp (h₃ ▸ hn (by decide) (by decide))
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num <;> first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm

omit [CharZero K] in
theorem pairing_root {a : Fin 4 → K} {b c d : K} (hi : Function.Injective a)
    (hr : ∀ i, root b c d (a i)) (j : Fin 3) :
    (b-pairing a j)*(4*d-pairing a j^2) = c^2 := by
  obtain ⟨hw,hb,hc,hd⟩ := vieta hi hr
  fin_cases j <;> norm_num [pairing,hb,hc,hd,hw] <;> ring

omit [CharZero K] in
theorem pair_centered {a : Fin 4 → K} {b c d : ℤ} (hi : Function.Injective a)
    (hr : ∀ i, root (b:K) c d (a i)) (j : Fin 3) :
    (3*pairing a j-b)^3+(P b d:K)*(3*pairing a j-b)+(Q b c d:K) = 0 := by
  unfold Q P
  push_cast
  linear_combination 27 * pairing_root hi hr j

theorem rational_pair {a : Fin 4 → K} {b c d : ℤ} [FiniteDimensional ℚ K]
    (hi : Function.Injective a) (hr : ∀ i, root (b:K) c d (a i))
    (h : ¬3 ∣ finrank ℚ K) :
    ∃ y : ℤ, (b-y)*(4*d-y^2) = c^2 := by
  let f := resolvent b c d
  let p := f.map (Int.castRingHom ℚ)
  have hm : p.Monic := (resolvent_monic b c d).map _
  have hn : p.natDegree = 3 := ((resolvent_monic b c d).natDegree_map _).trans (resolvent_degree b c d)
  have hex : ∃ q : ℚ, p.IsRoot q := by
    by_contra! hno
    have hir : Irreducible p := irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hn];decide) hno
    have hh : aeval (pairing a 0) p = 0 := by
      unfold p f resolvent
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
        Polynomial.map_C,map_mul,map_add,map_pow,aeval_X,Int.coe_castRingHom,map_intCast]
      push_cast
      linear_combination pairing_root hi hr 0
    have hd := minpoly.degree_dvd (show IsIntegral ℚ (pairing a 0) from ⟨p,hm,hh⟩)
    rw [← minpoly.eq_of_irreducible_of_monic hir hh hm,hn] at hd
    exact h hd
  obtain ⟨q,hq⟩ := hex
  have he : aeval q f = 0 := by
    rw [aeval_def,← eval_map]
    exact hq
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (show IsIntegral ℤ q from ⟨f,resolvent_monic _ _ _,he⟩)
  refine ⟨z,?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [← hz] at he
  unfold f resolvent at he
  simp [algebraMap_int_eq,map_ofNat] at he
  push_cast
  linear_combination he

end
end Matrices.Quartic
