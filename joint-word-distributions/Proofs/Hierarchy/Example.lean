module
public import Proofs.Hierarchy.Generators
public import Proofs.Hierarchy.DetectMatrix
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Module
theorem examples (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2) (a b : K)
        (C : Mat n) (v : Fin n → K),
      Nat.card K = 2^(2*n) ∧ v ≠ 0 ∧ (∀ j, (∑ i, C i j • v i) = a * v j) ∧
      (minpoly F a).natDegree = n ∧ n < (minpoly F b).natDegree := by
  suffices hh : ∀ (L K : Type) [Field L] [Fintype L] [CharP L 2]
      [Field K] [Fintype K] [CharP K 2], Nat.card L = 2^n → Nat.card K = 2^(2*n) →
      ∃ (a b : K) (C : Mat n) (v : Fin n → K),
      v ≠ 0 ∧ (∀ j, (∑ i, C i j • v i) = a * v j) ∧
      (minpoly F a).natDegree = n ∧ n < (minpoly F b).natDegree by
    let L := GaloisField 2 n
    let K := GaloisField 2 (2*n)
    let _ := Fintype.ofFinite L
    let _ := Fintype.ofFinite K
    have hc : Nat.card K = 2^(2*n) := GaloisField.card 2 (2*n) (by omega)
    obtain ⟨a,b,C,v,hv,he,ha,hb⟩ := hh L K (GaloisField.card 2 n hn.ne') hc
    exact ⟨K,inferInstance,inferInstance,inferInstance,a,b,C,v,hc,hv,he,ha,hb⟩
  intro L K _ _ _ _ _ _ cL cK
  have rank (U : Type) [Field U] [Fintype U] [CharP U 2] (m : ℕ)
      (hc : Nat.card U = 2^m) : finrank F U = m := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := F),
      show Fintype.card F = 2 by exact ZMod.card 2] at hc
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hc
  have hL := rank L n cL
  have hK := rank K (2*n) cK
  obtain ⟨f⟩ : Nonempty (L →ₐ[F] K) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rw [hL,hK];exact dvd_mul_left _ _)
  obtain ⟨a,_,pa⟩ := primitive L
  obtain ⟨b,_,pb⟩ := primitive K
  let B := Module.finBasisOfFinrankEq F L hL
  let C : Mat n := Matrix.of fun i j => B.repr (a*B j) i
  refine ⟨f a,b,C,fun i => f (B i),?_,?_,?_,?_⟩
  · intro h
    let i : Fin n := ⟨0,hn⟩
    exact (B.ne_zero i) (f.injective ((congrFun h i).trans (map_zero f).symm))
  · intro j
    have e := congrArg f (B.sum_repr (a*B j))
    rw [map_sum,map_mul f] at e
    simpa [C] using e
  · exact (congrArg Polynomial.natDegree (minpoly.algHom_eq f f.injective a)).trans (pa.degree.trans hL)
  · exact (show n < 2*n by omega).trans_eq (pb.degree.trans hK).symm

end TwoProfiles
