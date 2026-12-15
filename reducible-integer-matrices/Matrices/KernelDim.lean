module

public import Matrices.KernelSplit
public import Matrices.Cofactor
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section


/-! Dimensions of invariant spaces cut out by coprime factors (§3). -/
namespace Matrices

open Polynomial

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {A : Module.End K V} {f g : K[X]}

theorem maps_ker_aeval (A : Module.End K V) (f : K[X]) :
    ∀ x ∈ LinearMap.ker (aeval A f), A x ∈ LinearMap.ker (aeval A f) := by
  intro x hx
  have hc : aeval A f * A = A * aeval A f := by
    simpa only [map_mul, aeval_X] using congrArg (aeval A) (mul_comm f X)
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, hc, Module.End.mul_apply,
    LinearMap.mem_ker.mp hx, map_zero]

theorem restrict_aeval_apply {P : Submodule K V} (h : ∀ x ∈ P, A x ∈ P)
    (p : K[X]) (x : P) :
    (↑(aeval (A.restrict h) p x) : V) = aeval A p (x : V) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n c =>
    have hn : (↑((A.restrict h ^ n) x) : V) = (A ^ n) (x : V) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          LinearMap.coe_restrict_apply, ih]
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, hn]

theorem ker_restriction_annihilated (A : Module.End K V) (f : K[X]) :
    aeval (A.restrict (maps_ker_aeval A f)) f = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [restrict_aeval_apply]
  exact LinearMap.mem_ker.mp x.property

variable [FiniteDimensional K V]

theorem charpoly_dvd_pow_of_annihilated (ha : aeval A f = 0) :
    A.charpoly ∣ f ^ Module.finrank K V := by
  classical
  let b := Module.Free.chooseBasis K V
  let M := LinearMap.toMatrix b b A
  have hM : aeval M f = 0 := by
    change aeval (LinearMap.toMatrixAlgEquiv b A) f = 0
    rw [aeval_algHom_apply, ha, map_zero]
  obtain ⟨D, hD⟩ := polynomial_difference M f
  rw [hM, map_zero, sub_zero, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hD
  have hd := congrArg Matrix.det hD
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_mul,
    ← Matrix.charpoly, LinearMap.charpoly_toMatrix, ← Module.finrank_eq_card_chooseBasisIndex] at hd
  exact ⟨D.det, hd.trans (mul_comm _ _)⟩

theorem charpoly_product_restrictions {P Q : Submodule K V}
    (hc : IsCompl P Q) (hP : ∀ x ∈ P, A x ∈ P) (hQ : ∀ x ∈ Q, A x ∈ Q) :
    A.charpoly = (A.restrict hP).charpoly * (A.restrict hQ).charpoly := by
  let e := P.prodEquivOfIsCompl Q hc
  have he : (A.restrict hP).prodMap (A.restrict hQ) = e.symm.conj A := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.eq_symm_apply]
    simp only [e, Submodule.coe_prodEquivOfIsCompl', LinearMap.prodMap_apply,
      LinearMap.coe_restrict_apply, map_add]
  rw [← e.symm.charpoly_conj A, ← he, LinearMap.charpoly_prodMap]

/-- For a coprime split, each kernel carries precisely its factor, up to a unit. -/
theorem primary_restriction_associated (hc : IsCoprime f g) (hchar : A.charpoly = f*g) :
    Associated (A.restrict (maps_ker_aeval A f)).charpoly f := by
  have ha : aeval A (f * g) = 0 := by rw [← hchar, LinearMap.aeval_self_charpoly]
  have hcomp := primary_kernels_isCompl hc ha
  have he := charpoly_product_restrictions hcomp (maps_ker_aeval A f) (maps_ker_aeval A g)
  rw [hchar] at he
  have hf := charpoly_dvd_pow_of_annihilated (ker_restriction_annihilated A f)
  have hg := charpoly_dvd_pow_of_annihilated (ker_restriction_annihilated A g)
  apply associated_of_dvd_dvd
  · apply (hc.pow_left.of_isCoprime_of_dvd_left hf).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_right _ _
  · apply (hc.pow_right.of_isCoprime_of_dvd_right hg).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_right _ _

theorem primary_restriction_charpoly (hc : IsCoprime f g) (hchar : A.charpoly = f*g)
    (hf : f.Monic) :
    (A.restrict (maps_ker_aeval A f)).charpoly = f :=
  eq_of_monic_of_associated (LinearMap.charpoly_monic _) hf
    (primary_restriction_associated hc hchar)

theorem primary_kernel_finrank (hc : IsCoprime f g) (hchar : A.charpoly = f*g) :
    Module.finrank K (LinearMap.ker (aeval A f)) = f.natDegree := by
  have ha := primary_restriction_associated hc hchar
  have hne := (LinearMap.charpoly_monic (A.restrict (maps_ker_aeval A f))).ne_zero
  rw [← LinearMap.charpoly_natDegree (A.restrict (maps_ker_aeval A f))]
  exact le_antisymm (natDegree_le_of_dvd ha.dvd (ha.ne_zero_iff.mp hne))
    (natDegree_le_of_dvd ha.symm.dvd hne)

end Matrices
