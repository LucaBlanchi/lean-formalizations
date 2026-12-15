module

public import Matrices.QuarticOrbit
public import Matrices.QuarticInvariants
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

namespace Matrices.Quartic
open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K] [FiniteDimensional ℚ K]

theorem integer_square_fixed {x : K} {d : ℤ} (he : x^2 = (d:K))
    (hf : ∀ g : Gal(K/ℚ), g x = x) : ∃ z : ℤ, z^2 = d := by
  obtain ⟨q,hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).mpr hf
  have hh : IsSquare (d:ℚ) := by
    refine ⟨q,(algebraMap ℚ K).injective ?_⟩
    rw [map_mul,hq,← sq,he]
    simp
  obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp hh
  exact ⟨z,by rw [sq];exact hz.symm⟩

omit [CharZero K] [IsGalois ℚ K] [FiniteDimensional ℚ K] in
theorem pair_coeff {u w : K} {b d : ℤ}
    (hu : u^4+(b:K)*u^2+d = 0) (hw : w^4+(b:K)*w^2+d = 0) (hne : w^2 ≠ u^2) :
    u^2+w^2 = -(b:K) ∧ (u*w)^2 = (d:K) ∧ (u^2-w^2)^2 = (b:K)^2-4*d := by
  have hh : u^2+w^2 = -(b:K) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hw-hu
  have hp : (u*w)^2 = (d:K) := by linear_combination u^2*hh - hu
  refine ⟨hh,hp,?_⟩
  linear_combination (u^2+w^2-(b:K))*hh - 4*hp

theorem pair_d4 {u w : K} {b d : ℤ}
    (hu : u^4+(b:K)*u^2+d = 0) (hw : w^4+(b:K)*w^2+d = 0)
    (τ : Gal(K/ℚ)) (ht : τ u = w) (hne : w^2 ≠ u^2)
    (hb : ¬QuarticInvariantBad b d) : D4Orbit u w := by
  obtain ⟨hh,hp,hd⟩ := pair_coeff hu hw hne
  have hs (g : Gal(K/ℚ)) : g (u^2+w^2) = u^2+w^2 := by rw [hh];simp
  have hu' : u ≠ 0 := by
    intro hz
    rw [← ht,hz,map_zero] at hne
    exact hne rfl
  have hg (g : Gal(K/ℚ)) : Opposite (u*w) (g (u*w)) := by
    rw [opposite_square,← map_pow,hp,map_intCast]
  apply d4_of_flip hu' hs hg
  · by_contra! h
    exact hb (Or.inl (integer_square_fixed hp (fun g => (hg g).resolve_right (h g))))
  · by_contra! h
    apply hb
    right
    apply integer_square_fixed _ h
    rw [mul_pow,hp,hd]
    push_cast
    rfl
  · intro g
    rw [opposite_square,← map_pow,hd]
    simp [map_ofNat]
  · refine ⟨τ,?_⟩
    intro he
    have h := hs τ
    simp only [map_add,map_sub,map_pow,ht] at he h
    apply hne
    apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    linear_combination he+h

end
end Matrices.Quartic
