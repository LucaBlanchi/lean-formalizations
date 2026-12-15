module

public import Matrices.CubicVandermonde

@[expose] public section

namespace Matrices
open Polynomial Matrix
noncomputable section

def cubicP (f : ℤ[X]) := 9*f.coeff 1 - 3*f.coeff 2 ^ 2
def cubicQ (f : ℤ[X]) := 27*f.coeff 0 - 9*f.coeff 1*f.coeff 2 + 2*f.coeff 2 ^ 3

theorem cubic_expand {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 3) :
    f = C (f.coeff 0) + C (f.coeff 1)*X + C (f.coeff 2)*X^2 + X^3 := by
  have hh := f.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
  have hc : f.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  simpa [Finset.sum_range_succ,hc] using hh

variable {K : Type*} [Field K] [CharZero K]

theorem cubic_center {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 3)
    {x : K} (hx : aeval x (f.map (Int.castRingHom ℚ)) = 0) :
    (3*x+f.coeff 2)^3 + (cubicP f:K)*(3*x+f.coeff 2) + cubicQ f = 0 := by
  rw [← aeval_eq_aeval_map (by exact Subsingleton.elim _ _),cubic_expand hm hd] at hx
  simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,algebraMap_int_eq] at hx
  unfold cubicP cubicQ
  push_cast
  linear_combination 27*hx

omit [CharZero K] in
theorem cubic_pair {u v p q : K} (hu : u^3+p*u+q = 0) (hv : v^3+p*v+q = 0)
    (hne : u ≠ v) : u^2+u*v+v^2+p = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hu-hv

omit [CharZero K] in
theorem cubic_vandermonde {v : Fin 3 → K} {p q : K}
    (hi : Function.Injective v) (hv : ∀ i, v i^3+p*v i+q = 0) :
    (vandermonde v).det ^ 2 = -4*p^3-27*q^2 := by
  have h₁ := cubic_pair (hv 0) (hv 1) (hi.ne (by decide))
  have h₂ := cubic_pair (hv 0) (hv 2) (hi.ne (by decide))
  have he : v 2 = -v 0-v 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (by decide : (1:Fin 3) ≠ 2)))
    linear_combination h₁-h₂
  have hp : p = -(v 0^2+v 0*v 1+v 1^2) := by linear_combination h₁
  have hq : q = v 0*v 1*(v 0+v 1) := by linear_combination hv 0 - v 0*h₁
  rw [det_fin_three]
  norm_num [vandermonde_apply,he,hp,hq]
  ring

theorem cubic_discriminant_square {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 3)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (he : ¬FullSymmetric 3 (f.map (Int.castRingHom ℚ))) :
    ∃ z : ℤ, z^2+27*(cubicQ f)^2 = -4*(cubicP f)^3 := by
  obtain ⟨a,φ,ha,hr,hφ,ht,hk⟩ := exceptional_labels hm hd hi
  have hn := exceptional_not_surjective ha hr ht he
  have hu := exceptional_index_two hφ hn (by
    obtain ⟨k,hk⟩ := hk
    exact ⟨k,by rw [hk];norm_num;ring⟩)
  let v (i : Fin 3) := 3*a i+(f.coeff 2 : Quartic.RootField f)
  have hv : Function.Injective v := fun i j h =>
    ha (mul_left_cancel₀ (by norm_num : (3:Quartic.RootField f) ≠ 0) (add_right_cancel h))
  have hσ (g : Gal(Quartic.RootField f/ℚ)) (i) : g (v i) = v (φ g i) := by
    unfold v
    rw [map_add,map_mul,map_ofNat,map_intCast,ht]
  have hD : (vandermonde v).det ^ 2 = ((-4*(cubicP f)^3-27*(cubicQ f)^2:ℤ) :
      Quartic.RootField f) := by
    rw [cubic_vandermonde hv (fun i => cubic_center hm hd (hr i))]
    push_cast
    rfl
  obtain ⟨z,hz⟩ := Quartic.integer_square_fixed hD (vandermonde_fixed hσ hu)
  exact ⟨z,by linarith⟩

end
end Matrices
