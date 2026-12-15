module

public import Matrices.KernelDim
public import Matrices.PrimaryCases

@[expose] public section


namespace Matrices
open Polynomial Module Matrix

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {A : Module.End K V} {f : K[X]} {k l m : ℕ}

/-- The diagonal blocks in any basis adapted to the primary kernel carry
the prescribed factors. No complementary kernel basis is needed. -/
theorem primary_diagonal_blocks (b : Basis (Fin k ⊕ Fin l) K V)
    (hi : Irreducible f) (hchar : A.charpoly = f^m) (hf : f.Monic)
    (hk : k = f.natDegree) (hm : 1 ≤ m)
    (hs : Submodule.span K (Set.range (fun i : Fin k => b (.inl i))) =
      LinearMap.ker (aeval A f)) :
    (LinearMap.toMatrix b b A).toBlocks₂₁ = 0 ∧
    (LinearMap.toMatrix b b A).toBlocks₁₁.charpoly = f ∧
    (LinearMap.toMatrix b b A).toBlocks₂₂.charpoly = f^(m-1) := by
  let W := LinearMap.ker (aeval A f)
  let c : Basis (Fin k) K W :=
    (Basis.span (b.linearIndependent.comp Sum.inl Sum.inl_injective)).map
      (LinearEquiv.ofEq _ _ hs)
  have he (i : Fin k) : (c i : V) = b (.inl i) := by
    rw [show c i = _ from Basis.map_apply _ _ _, Basis.span_apply]
    rfl
  have hr (x : W) (i : Fin k ⊕ Fin l) :
      b.repr (x : V) i = Sum.elim (fun j => c.repr x j) (fun _ => 0) i := by
    have hu : (∑ j, c.repr x j • b (.inl j)) = (x : V) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, he] using
        congrArg (fun z : W => (z : V)) (c.sum_repr x)
    have h := congrFun (b.repr_sum_self
      (Sum.elim (fun j => c.repr x j) (fun _ => 0))) i
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul,
      Finset.sum_const_zero, add_zero, hu] using h
  let D := A.restrict (maps_ker_aeval A f)
  have ha (j : Fin k) : (D (c j) : V) = A (b (.inl j)) := by
    rw [← he]
    rfl
  have hz : (LinearMap.toMatrix b b A).toBlocks₂₁ = 0 := by
    ext i j
    change LinearMap.toMatrix b b A (.inr i) (.inl j) = 0
    rw [LinearMap.toMatrix_apply, ← ha, hr]
    rfl
  have hb : (LinearMap.toMatrix b b A).toBlocks₁₁ = LinearMap.toMatrix c c D := by
    ext i j
    change LinearMap.toMatrix b b A (.inl i) (.inl j) = _
    rw [LinearMap.toMatrix_apply, ← ha, hr, LinearMap.toMatrix_apply]
    rfl
  have hB : (LinearMap.toMatrix b b A).toBlocks₁₁.charpoly = f := by
    rw [hb, LinearMap.charpoly_toMatrix]
    have hd := charpoly_dvd_pow_of_annihilated (ker_restriction_annihilated A f)
    obtain ⟨a,_,ha⟩ := (dvd_prime_pow hi.prime (Module.finrank K W)).mp hd
    have he := eq_of_monic_of_associated (LinearMap.charpoly_monic D) (hf.pow a) ha
    have hd' := congrArg Polynomial.natDegree he
    rw [LinearMap.charpoly_natDegree,natDegree_pow] at hd'
    have hw : Module.finrank K W = k := by simpa using Module.finrank_eq_card_basis c
    rw [hw,hk] at hd'
    have ha1 : a = 1 := by nlinarith [hi.natDegree_pos]
    simpa only [ha1,pow_one] using he
  refine ⟨hz, hB, mul_left_cancel₀ hf.ne_zero ?_⟩
  have hprod := congrArg Matrix.charpoly (Matrix.fromBlocks_toBlocks (LinearMap.toMatrix b b A))
  rw [hz, Matrix.charpoly_fromBlocks_zero₂₁, hB, LinearMap.charpoly_toMatrix, hchar] at hprod
  rw [← pow_succ',Nat.sub_add_cancel hm]
  exact hprod

end Matrices
