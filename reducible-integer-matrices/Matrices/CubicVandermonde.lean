module

public import Matrices.CubicAction

@[expose] public section

namespace Matrices
open Polynomial Module Matrix
noncomputable section

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K] [FiniteDimensional ℚ K]

theorem exceptional_index_two {φ : Gal(K/ℚ) →* Equiv.Perm (Fin n)}
    (hi : Function.Injective φ) (hs : ¬ Function.Surjective φ)
    (hd : n.factorial ∣ 2*finrank ℚ K) :
    φ.range = alternatingGroup (Fin n) := by
  have hc : Nat.card φ.range = finrank ℚ K := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv,IsGalois.card_aut_eq_finrank]
  have he := φ.range.index_mul_card
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at he
  have hh : φ.range.index ∣ 2 := by
    rw [← he] at hd
    exact (mul_dvd_mul_iff_right (Module.finrank_pos (R := ℚ) (M := K)).ne').mp hd
  have hn : φ.range.index ≠ 1 := fun h =>
    hs (MonoidHom.range_eq_top.mp (Subgroup.index_eq_one.mp h))
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  exact ((Nat.dvd_prime Nat.prime_two).mp hh).resolve_left hn

omit [IsGalois ℚ K] [FiniteDimensional ℚ K] in
theorem vandermonde_fixed {a : Fin n → K} {φ : Gal(K/ℚ) →* Equiv.Perm (Fin n)}
    (ht : ∀ g i, g (a i) = a (φ g i)) (hp : φ.range = alternatingGroup (Fin n))
    (g : Gal(K/ℚ)) :
    g (vandermonde a).det = (vandermonde a).det := by
  have hh : Equiv.Perm.sign (φ g) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp (hp ▸ (show φ g ∈ φ.range from ⟨g,rfl⟩))
  have he : g.toRingEquiv.toRingHom.mapMatrix (vandermonde a) =
      (vandermonde a).submatrix (φ g) id := by
    ext i j
    change g (a i ^ j.val) = a (φ g i) ^ j.val
    rw [map_pow,ht]
  change g.toRingEquiv.toRingHom _ = _
  rw [RingHom.map_det,he,det_permute,hh]
  simp

end
end Matrices
