module

public import Matrices.PrescribedFinitePivot
public import Matrices.LocalOrderGlobal

@[expose] public section

namespace Matrices.Prescribed
open NumberField IsDedekindDomain
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a d : ℕ}

abbrev finInt (K : Type) [Field K] [NumberField K] := (integralFiniteMap K).range

def diagInt (K : Type) [Field K] [NumberField K] : 𝓞 K →+* FinRing K :=
  (algebraMap K (FinRing K)).comp (algebraMap (𝓞 K) K)

theorem diagInt_mem (x : 𝓞 K) : diagInt K x ∈ finInt K :=
  (additive_diagonal_integral (algebraMap (𝓞 K) K x)).mpr ⟨x,rfl⟩

theorem finite_mod_approx (hd : d ≠ 0) {x : FinRing K} (hx : x ∈ finInt K) :
    ∃ z : 𝓞 K, ∃ y ∈ finInt K,x = diagInt K z + d • y := by
  let f := algebraMap K (FinRing K)
  have he : f (d:K) * f (d:K)⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ (by exact_mod_cast hd),map_one]
  obtain ⟨b,hb⟩ := additive_finite_approx (f (d:K)⁻¹ * x)
  let y := f (d:K)⁻¹ * x - f b
  have hy : y ∈ finInt K := hb
  have ht : d • y = x - f ((d:K)*b) := by
    rw [nsmul_eq_mul,← map_natCast f]
    unfold y
    rw [mul_sub,← mul_assoc,he,one_mul,map_mul]
  have hi : f ((d:K)*b) ∈ finInt K := by
    rw [← sub_sub_cancel x (f _),← ht]
    exact (finInt K).sub_mem hx ((finInt K).toAddSubgroup.nsmul_mem hy _)
  obtain ⟨z,hz⟩ := (additive_diagonal_integral _).mp hi
  refine ⟨z,y,hy,?_⟩
  rw [ht,diagInt,RingHom.comp_apply,hz]
  change x = f _ + (x - f _)
  abel

def diagVec : (Fin a → 𝓞 K) →ₗ[ℤ] (Fin a → FinRing K) :=
  { toFun := fun x i => diagInt K (x i)
    map_add' := by intros;ext i : 1;exact map_add _ _ _
    map_smul' := by intros;ext i : 1;exact map_zsmul _ _ _ }

def integralVec (x : Fin a → FinRing K) := ∀ i,x i ∈ finInt K

theorem integralVec_diag (x : Fin a → 𝓞 K) : integralVec (diagVec x) :=
  fun i => diagInt_mem (x i)

theorem finite_vec_approx (hd : d ≠ 0) {x : Fin a → FinRing K} (hx : integralVec x) :
    ∃ z : Fin a → 𝓞 K, ∃ y, integralVec y ∧ x = diagVec z + d • y := by
  choose z y hy he using fun i => finite_mod_approx hd (hx i)
  exact ⟨z,y,hy,funext he⟩

theorem diagVec_smul (t : 𝓞 K) (z : Fin a → 𝓞 K) :
    diagVec (t • z) = diagInt K t • diagVec z := funext fun i => map_mul (diagInt K) t (z i)

theorem diagVec_div (hd : d ≠ 0) {x : Fin a → 𝓞 K} {y : Fin a → FinRing K}
    (hy : integralVec y) (he : diagVec x = d • y) :
    ∃ z : Fin a → 𝓞 K, x = d • z := by
  let f := algebraMap K (FinRing K)
  let g := algebraMap (𝓞 K) K
  have hc : (d:K) ≠ 0 := by exact_mod_cast hd
  have hm (i : Fin a) : f ((d:K)⁻¹ * g (x i)) ∈ finInt K := by
    have hh : f (g (x i)) = d • y i := congrFun he i
    rw [map_mul,hh,nsmul_eq_mul,← map_natCast f,← mul_assoc,← map_mul,inv_mul_cancel₀ hc, map_one,one_mul]
    exact hy _
  choose z hz using fun i => (additive_diagonal_integral _).mp (hm i)
  refine ⟨z,funext fun i => ?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  rw [Pi.smul_apply,nsmul_eq_mul,map_mul,map_natCast,hz,← mul_assoc,mul_inv_cancel₀ hc,one_mul]

end
end Matrices.Prescribed
