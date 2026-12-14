module

public import AiMath.LittlewoodCollisionLocalLimit
public import OdlyzkoPoonen.Analysis.AffinePowerLeadingTerm
public import OdlyzkoPoonen.Analysis.ResidueClassBounds

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

/-- The two parity classes have the same leading coefficient. Affine
reindexing retains the one-power improvement in the remainder. -/
theorem collision_local_limit_power (d : ℕ) :
    (fun m : ℕ => primeCollisionMass (d+1) m-
      (m:ℝ)^(-(d:ℝ)/2)*(2:ℝ)^((d:ℝ)/2)*
        (Real.pi^(-(d:ℝ)/2)/Real.sqrt ((d:ℝ)+1)))=O[atTop]
      (fun m : ℕ => (m:ℝ)^(-(d:ℝ)/2-1)) := by
  apply isBigO_of_residue_classes (q:=2) (by omega)
  intro r
  have hblock := collision_local_limit_block d r.val
  have hblock' := hblock.trans
    (nat_affine_rpow_isTheta (by omega : 0<2) r.val (-(d:ℝ)/2-1)).symm.isBigO
  have hchange := (affine_rpow_leading_error (by omega : 0<2) r.val (-(d:ℝ)/2)).const_mul_left
    (Real.pi^(-(d:ℝ)/2)/Real.sqrt ((d:ℝ)+1))
  have he := hblock'.add hchange
  have hneg : -(-(d:ℝ)/2)=(d:ℝ)/2 := by ring
  simp only [hneg,Nat.cast_ofNat] at he
  convert! he using 1
  funext k
  ring

/-- The local-limit formula (4.3), with its exact constant and an absolute
error one full inverse power smaller. The statement covers both parities
of the trial count and any fixed number d+1 of independent binomials. -/
theorem collision_local_limit (d : ℕ) :
    (fun m : ℕ => primeCollisionMass (d+1) m-
      (1/Real.sqrt ((d:ℝ)+1))*(2/(Real.pi*(m:ℝ)))^((d:ℝ)/2))=O[atTop]
      (fun m : ℕ => (m:ℝ)^(-(d:ℝ)/2-1)) := by
  apply (collision_local_limit_power d).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0:ℝ)≤m := Nat.cast_nonneg m
  have he : (2/(Real.pi*(m:ℝ)))^((d:ℝ)/2)=
      (2:ℝ)^((d:ℝ)/2)*Real.pi^(-(d:ℝ)/2)*(m:ℝ)^(-(d:ℝ)/2) := by
    rw [Real.div_rpow (by norm_num : (0:ℝ)≤2) (mul_nonneg Real.pi_nonneg hm0),
      Real.mul_rpow Real.pi_nonneg hm0]
    rw [neg_div,Real.rpow_neg Real.pi_nonneg,Real.rpow_neg hm0]
    ring
  rw [he]
  ring

/-- Prime-indexed form used by the preprint; primeness is needed for the
preceding divisibility identity, not for the binomial local limit itself. -/
theorem prime_collision_local_limit {ell : ℕ} (hp : ell.Prime) :
    (fun m : ℕ => primeCollisionMass ell m-
      (1/Real.sqrt (ell:ℝ))*(2/(Real.pi*(m:ℝ)))^(((ell-1:ℕ):ℝ)/2))=O[atTop]
      (fun m : ℕ => (m:ℝ)^(-((ell-1:ℕ):ℝ)/2-1)) := by
  have he : ell-1+1=ell := Nat.sub_add_cancel hp.pos
  have hcast : ((ell-1:ℕ):ℝ)+1=(ell:ℝ) := by exact_mod_cast he
  simpa only [he,hcast] using collision_local_limit (ell-1)

#print axioms prime_collision_local_limit
end AiMath.Littlewood
