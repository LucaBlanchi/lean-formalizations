module

public import Matrices.QuarticPair
public import Matrices.QuarticReducible
public import Matrices.ExceptionalCounts

@[expose] public section

namespace Matrices.Quartic
open Polynomial
noncomputable section

abbrev RootField (f : ℤ[X]) := jointField (fun _ : Fin 1 => f)

theorem root_exists {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 4) :
    ∃ x : RootField f, aeval x (f.map (Int.castRingHom ℚ)) = 0 := by
  let p := f.map (Int.castRingHom ℚ)
  have he : (∏ _i : Fin 1, f).map (algebraMap ℤ ℚ) = p := by simp [p]
  have hs : (p.map (algebraMap ℚ (RootField f))).Splits := by
    rw [← he]
    exact Polynomial.SplittingField.splits _
  obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by
    rw [(hm.map _).natDegree_map,hm.natDegree_map,hd];decide))
  exact ⟨x,by rw [← eval_map_algebraMap];exact hx⟩

theorem centeredEven_poly {A : IntSquare 4} (ha : CenteredEven A) :
    let l : ℚ[X] := C 4 * X - C (A.trace : ℚ)
    C 256 * A.charpoly.map (Int.castRingHom ℚ) =
      l^4 + C (quarticB A:ℚ)*l^2 + C (quarticD A:ℚ) := by
  apply Polynomial.funext
  intro x
  rw [← Matrix.charpoly_map]
  simpa only [eval_mul,eval_C,eval_add,eval_pow,eval_sub,eval_X] using centeredEven_eval ha x

variable {K : Type*} [Field K] [CharZero K]

theorem centeredEven_aeval {A : IntSquare 4} (ha : CenteredEven A) (x : K) :
    aeval x (A.charpoly.map (Int.castRingHom ℚ)) = 0 ↔
      (4*x-(A.trace:K))^4 + (quarticB A:K)*(4*x-A.trace)^2 + (quarticD A:K) = 0 := by
  have hh := congrArg (aeval x) (centeredEven_poly ha)
  simp only [map_mul,map_add,map_pow,map_sub,aeval_X,map_ofNat,map_intCast] at hh
  rw [← hh]
  exact (mul_eq_zero.trans (or_iff_right (by norm_num : (256:K) ≠ 0))).symm

theorem square_moves [IsGalois ℚ K] [FiniteDimensional ℚ K]
    {p : ℚ[X]} (hm : p.Monic) (hi : Irreducible p) (hd : p.natDegree = 4)
    {x : K} (hx : aeval x p = 0) (t : ℤ) :
    ∃ τ : Gal(K/ℚ), (τ (4*x-t))^2 ≠ (4*x-t)^2 := by
  by_contra! h
  obtain ⟨q,hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) ((4*x-t)^2)).mpr
    (fun g => by rw [map_pow,h])
  let f := centeredFactor ((t:ℚ)/4) (-q/16)
  have hf : aeval x f = 0 := by
    unfold f centeredFactor
    simp only [map_add,map_pow,map_sub,map_div₀,map_neg,aeval_C,aeval_X,map_ofNat,map_intCast,hq]
    ring
  have he := minpoly.eq_of_irreducible_of_monic hi hx hm
  have he' := minpoly.dvd ℚ x hf
  rw [← he] at he'
  have hu := natDegree_le_of_dvd he' (centeredFactor_monic _ _).ne_zero
  rw [hd,centeredFactor_degree] at hu
  omega

end
end Matrices.Quartic
