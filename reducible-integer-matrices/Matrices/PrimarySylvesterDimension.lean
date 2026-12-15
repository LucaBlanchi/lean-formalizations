module

public import Matrices.PrimarySylvester
public import Matrices.PrimaryWitness
public import Matrices.PrimaryCases

@[expose] public section


namespace Matrices
open Matrix Polynomial Module

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι K} {C : Matrix κ κ K}
    {Z : Matrix ι κ K} {f : K[X]} {m : ℕ}

theorem aeval_block_upper (B : Matrix ι ι K) (C : Matrix κ κ K) (Z : Matrix ι κ K) (p : K[X]) :
    ∃ Y, aeval (fromBlocks B Z 0 C) p = fromBlocks (aeval B p) Y 0 (aeval C p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q, by simp only [map_add, hP, hQ, fromBlocks_add, add_zero]⟩
  | monomial n c =>
    have hpow : ∃ Y, (fromBlocks B Z 0 C)^n = fromBlocks (B^n) Y 0 (C^n) := by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨Y,hY⟩ := ih
        exact ⟨B^n * Z + Y * C, by simp [pow_succ, hY, fromBlocks_multiply]⟩
    obtain ⟨Y,hY⟩ := hpow
    exact ⟨c • Y, by simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, hY, fromBlocks_smul]⟩

theorem primary_tail_minpoly (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    minpoly K C = f ^ (m+1) := by
  have hm : f.Monic := hB ▸ B.charpoly_monic
  rcases primary_cases hm hf hC with h|⟨s,hs,h⟩
  · exact h
  obtain ⟨Y,hY⟩ := aeval_block_upper B C Z f
  obtain ⟨X,hX⟩ := aeval_block_upper B C Z (f ^ s)
  have he : aeval (fromBlocks B Z 0 C) (f ^ (s+1)) = 0 := by
    have h0 : aeval B f = 0 := by rw [← hB, Matrix.aeval_self_charpoly]
    rw [pow_succ', map_mul, hY, hX, h0, h]
    simp [fromBlocks_multiply]
  have hd := minpoly.dvd K _ he
  rw [hA, pow_dvd_pow_iff hf.ne_zero hf.not_isUnit] at hd
  omega

theorem sylvester_kernel_eval_injective {x : κ → K} {d : ℕ}
    (b : Basis (Fin d) K (κ → K)) (hb : ∀ i, b i = (C.toLin' ^ i.val) x)
    (B : Matrix ι ι K) : Function.Injective
      (fun X : LinearMap.ker (sylvester B C) => X.val *ᵥ x) := by
  intro X Y h
  have he (Z : LinearMap.ker (sylvester B C)) (i : ℕ) :
      Z.val *ᵥ ((C.toLin' ^ i) x) = (B.toLin' ^ i) (Z.val *ᵥ x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hz : Z.val * C = B * Z.val := sub_eq_zero.mp Z.property
      rw [pow_succ', pow_succ' B.toLin', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      change Z.val *ᵥ C *ᵥ _ = B *ᵥ Z.val *ᵥ _
      rw [mulVec_mulVec, hz, mulVec_mulVec]
  apply Subtype.ext
  apply Matrix.toLin'.injective
  apply b.ext
  intro i
  rw [hb]
  change X.val *ᵥ _ = Y.val *ᵥ _
  rw [he, he, show X.val *ᵥ x = Y.val *ᵥ x from h]

theorem primary_tail_cyclic (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    ∃ (x : κ → K) (b : Basis (Fin ((m+1)*f.natDegree)) K (κ → K)),
      ∀ i, b i = (C.toLin' ^ i.val) x := by
  apply exists_primary_orbit_basis hf (by omega)
  · rw [Matrix.minpoly_toLin', primary_tail_minpoly hf hB hC hA]
  · rw [finrank_pi, ← C.charpoly_natDegree_eq_dim, hC, natDegree_pow]

theorem primary_sylvester_finrank (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    finrank K (Matrix ι κ K ⧸ LinearMap.range (sylvester B C)) = f.natDegree := by
  obtain ⟨x,b,hb⟩ := primary_tail_cyclic hf hB hC hA
  let ev : LinearMap.ker (sylvester B C) →ₗ[K] (ι → K) :=
    { toFun := fun X => X.val *ᵥ x
      map_add' := fun X Y => Matrix.add_mulVec X.val Y.val x
      map_smul' := fun a X => Matrix.smul_mulVec a X.val x }
  have hk := LinearMap.finrank_le_finrank_of_injective (f := ev)
    (sylvester_kernel_eval_injective b hb B)
  rw [finrank_pi, ← B.charpoly_natDegree_eq_dim, hB] at hk
  have he := (primary_sylvester_orbit hf hB hC hA).fintype_card_le_finrank
  rw [Fintype.card_fin] at he
  have ht := (sylvester B C).finrank_range_add_finrank_ker
  have hq := (LinearMap.range (sylvester B C)).finrank_quotient_add_finrank
  omega

end Matrices
