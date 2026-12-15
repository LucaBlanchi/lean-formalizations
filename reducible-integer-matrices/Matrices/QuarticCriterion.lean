module

public import Matrices.QuarticResolvent
public import Matrices.CubicDiscriminant

@[expose] public section

namespace Matrices.Quartic
open Polynomial Matrix Module Finset
noncomputable section

def SquareResolvent (b c d : ℤ) : Prop :=
  ∃ z : ℤ, z^2 + 27*Q b c d ^ 2 = -4 * P b d ^ 3


variable {K : Type*} [Field K]

theorem vandermonde_resolvent (a : Fin 4 → K) (b : K) :
    (vandermonde (fun i => 3*pairing a i-b)).det = -27*(vandermonde a).det := by
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde,Fin.prod_univ_three,Fin.prod_univ_four,
    show Ioi (0:Fin 3) = {1,2} by decide,show Ioi (1:Fin 3) = {2} by decide,
    show Ioi (2:Fin 3) = ∅ by decide,show Ioi (0:Fin 4) = {1,2,3} by decide,
    show Ioi (1:Fin 4) = {2,3} by decide,show Ioi (2:Fin 4) = {3} by decide,
    show Ioi (3:Fin 4) = ∅ by decide]
  norm_num [pairing]
  ring

theorem square_resolvent [CharZero K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    {a : Fin 4 → K} {b c d : ℤ} (hi : Function.Injective a)
    (hr : ∀ i, root (b:K) c d (a i))
    (hf : ∀ g : Gal(K/ℚ), g (vandermonde a).det = (vandermonde a).det) : SquareResolvent b c d := by
  let v (i : Fin 3) := 3*pairing a i-(b:K)
  have hv : Function.Injective v := fun i j h =>
    pairing_injective hi (mul_left_cancel₀ (by norm_num : (3:K) ≠ 0) (sub_left_inj.mp h))
  have hd : (vandermonde v).det ^ 2 = ((-4*P b d ^3-27*Q b c d ^2:ℤ):K) := by
    rw [cubic_vandermonde hv (pair_centered hi hr)]
    push_cast
    rfl
  have hh (g : Gal(K/ℚ)) : g (vandermonde v).det = (vandermonde v).det := by
    unfold v
    rw [vandermonde_resolvent,map_mul,map_neg,map_ofNat,hf]
  obtain ⟨z,hz⟩ := integer_square_fixed hd hh
  exact ⟨z,by linarith⟩

theorem exceptional_criterion {A : IntSquare 4}
    (hi : Irreducible (A.map (Int.castRingHom ℚ)).charpoly)
    (he : ¬ FullSymmetric 4 (A.map (Int.castRingHom ℚ)).charpoly) :
    Paired (quarticB A) (quarticC A) (quarticD A) ∨
      SquareResolvent (quarticB A) (quarticC A) (quarticD A) := by
  rw [Matrix.charpoly_map] at hi he
  obtain ⟨a,φ,ha,hr,hφ,ht,hk⟩ := exceptional_labels A.charpoly_monic
    (by simp : A.charpoly.natDegree = 4) hi
  let K := RootField A.charpoly
  let u (i : Fin 4) := 4*a i-(A.trace : K)
  have hu : Function.Injective u := fun i j h =>
    ha (mul_left_cancel₀ (by norm_num : (4:K) ≠ 0) (sub_left_inj.mp h))
  have hroot (i) : root (quarticB A:K) (quarticC A) (quarticD A) (u i) :=
    quartic_aeval A (hr i)
  by_cases h : 3 ∣ finrank ℚ K
  · have hn := exceptional_not_surjective ha hr ht he
    have hu' := exceptional_index_two hφ hn (by
      change 24 ∣ 2*finrank ℚ K
      change 4 ∣ finrank ℚ K at hk
      omega)
    have hσ (g : Gal(K/ℚ)) (i) : g (u i) = u (φ g i) := by
      unfold u
      rw [map_sub,map_mul,map_ofNat,map_intCast,ht]
    exact Or.inr (square_resolvent hu hroot (vandermonde_fixed hσ hu'))
  · exact Or.inl (rational_pair hu hroot h)

end
end Matrices.Quartic
