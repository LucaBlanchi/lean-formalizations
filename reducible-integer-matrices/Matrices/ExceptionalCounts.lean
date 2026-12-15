module

public import Matrices.JointIrreducible
public import Matrices.NoLinear
public import Matrices.Counts
public import Matrices.FactorCoefficientBound

@[expose] public section

namespace Matrices

open Polynomial Finset

noncomputable section

/-- The natural action on n distinct roots of the given monic integral polynomial. -/
def FullSymmetric (n : ℕ) (f : ℚ[X]) : Prop :=
  RationalFullGalois (fun _ : Fin 1 => n) (fun _ => f)

/-- Section 8, including reducible characteristic polynomials. -/
def exceptionalCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ¬FullSymmetric n A.charpoly)).card

def exceptionalIrreducibles (n : ℕ) (b : Body) (T : ℝ) : Finset (Mat n) :=
  family b T fun A => Irreducible A.charpoly ∧ ¬FullSymmetric n A.charpoly

def weightedIntegral (n : ℕ) (T : ℝ) (P : ℤ[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ ∀ k, |(P.coeff k : ℝ)| ≤
    (2 * max 1 (n : ℝ)) ^ n * T ^ (n - k)

lemma weightedIntegral_finite (n : ℕ) (T : ℝ) :
    {P | weightedIntegral n T P}.Finite := by
  let R (k : Fin (n+1)) := ⌊(2 * max 1 (n : ℝ)) ^ n * T ^ (n - k.val)⌋
  let v (P : ℤ[X]) (k : Fin (n+1)) := P.coeff k.val
  have hh : (Set.univ.pi fun k => Set.Icc (-(R k)) (R k)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  apply Set.Finite.of_finite_image (f := v) (hh.subset ?_)
  · intro P hP Q hQ he
    exact (ext_iff_natDegree_le hP.2.1.le hQ.2.1.le).mpr fun i hi =>
      congrFun he ⟨i,Nat.lt_succ_of_le hi⟩
  · rintro _ ⟨P,hP,rfl⟩ k _
    have hb := hP.2.2 k.val
    refine ⟨?_,Int.le_floor.mpr ((le_abs_self _).trans hb)⟩
    rw [neg_le, Int.le_floor, Int.cast_neg]
    exact (neg_le_abs _).trans hb

def exceptionalPolynomials (n : ℕ) (T : ℝ) : Finset ℚ[X] := by
  classical
  exact ((weightedIntegral_finite n T).toFinset.image
    (Polynomial.map (Int.castRingHom ℚ))).filter fun f => Irreducible f ∧ ¬FullSymmetric n f

lemma exceptional_decomposition {n : ℕ} (hn : 0 < n) (b : Body) (T : ℝ) :
    exceptionalCount n b T = reducibleCount n b T + (exceptionalIrreducibles n b T).card := by
  classical
  let A := family b T (fun A : Mat n => ¬ Irreducible A.charpoly)
  let B := exceptionalIrreducibles n b T
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_family.mp hx).2 (mem_family.mp hy).2.1
  have he : family b T (fun A : Mat n => ¬FullSymmetric n A.charpoly) = A ∪ B := by
    ext x
    have hh : FullSymmetric n x.charpoly → Irreducible x.charpoly :=
      fun h => RationalFullGalois.irreducible h (fun _ => ⟨x.charpoly_monic, by simp⟩) 0 hn
    simp only [A, B, exceptionalIrreducibles, mem_union, mem_family]
    tauto
  exact (congrArg card he).trans (card_union_of_disjoint hd)

lemma exceptional_image {n : ℕ} {b : Body} {T : ℝ} (hT : 0 ≤ T) {A : Mat n}
    (hA : A ∈ exceptionalIrreducibles n b T) : A.charpoly ∈ exceptionalPolynomials n T := by
  classical
  obtain ⟨h,hh⟩ := mem_family.mp hA
  obtain ⟨B,rfl⟩ := h.integer_lift
  have he (i j : Fin n) : |(B i j : ℝ)| ≤ T := by
    obtain ⟨z,hz,hb⟩ := h.1 i j
    have hz' : B i j = z := Int.cast_injective (α := ℚ) hz
    rwa [hz']
  refine mem_filter.mpr ⟨mem_image.mpr ⟨B.charpoly, ?_, (B.charpoly_map _).symm⟩,hh⟩
  refine (Set.Finite.mem_toFinset _).mpr ⟨B.charpoly_monic, by simp, fun k => ?_⟩
  simpa using factor_coefficient_bound hT he B.charpoly_monic (dvd_refl _) k

def charpolyMultiplicity (n : ℕ) (b : Body) (T : ℝ) (f : ℚ[X]) : ℕ :=
  (family b T fun A : Mat n => A.charpoly = f).card

theorem exceptional_count_exact {n : ℕ} (hn : 0 < n) (b : Body) {T : ℝ} (hT : 0 ≤ T) :
    exceptionalCount n b T - reducibleCount n b T =
      ∑ f ∈ exceptionalPolynomials n T, charpolyMultiplicity n b T f := by
  classical
  rw [exceptional_decomposition hn, Nat.add_sub_cancel_left]
  let S := exceptionalIrreducibles n b T
  have hh := sum_fiberwise_of_maps_to (s := S) (t := exceptionalPolynomials n T)
    (g := fun A => A.charpoly) (fun _ ha => exceptional_image hT ha) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hh
  rw [← hh]
  refine sum_congr rfl fun f hf => congrArg card ?_
  have hi := (mem_filter.mp hf).2
  ext A
  simp only [S, exceptionalIrreducibles, mem_filter, mem_family]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩

end
end Matrices
