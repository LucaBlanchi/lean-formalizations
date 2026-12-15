module

public import Matrices.PrescribedSplit
public import Mathlib.RingTheory.PowerBasis

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Matrix Module

variable {K E ι κ : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype κ] [DecidableEq κ]
    {B : Matrix ι ι K} {C : Matrix κ κ K} {a b : ℕ}

noncomputable section

/-- View an E-linear matrix in the two chosen K-coordinate systems. -/
def restrictEntries (u : (ι → K) ≃ₗ[K] (Fin a → E))
    (v : (κ → K) ≃ₗ[K] (Fin b → E)) :
    Matrix (Fin a) (Fin b) E →ₗ[K] Matrix ι κ K where
  toFun M := LinearMap.toMatrix'
    (u.symm.toLinearMap ∘ₗ M.toLin'.restrictScalars K ∘ₗ v.toLinearMap)
  map_add' x y := by
    rw [← map_add]
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext
    intro z
    simp
  map_smul' c M := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext
    intro z
    simp [Matrix.smul_mulVec]

theorem restrictEntries_mulVec (u : (ι → K) ≃ₗ[K] (Fin a → E))
    (v : (κ → K) ≃ₗ[K] (Fin b → E)) (M : Matrix (Fin a) (Fin b) E) (x : κ → K) :
    u (restrictEntries u v M *ᵥ x) = M *ᵥ v x := by
  simp [restrictEntries]

theorem restrictEntries_injective (u : (ι → K) ≃ₗ[K] (Fin a → E))
    (v : (κ → K) ≃ₗ[K] (Fin b → E)) : Function.Injective (restrictEntries u v) := by
  intro M N he
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨y,rfl⟩ := v.surjective x
  rw [← restrictEntries_mulVec u v M,← restrictEntries_mulVec u v N,he]

theorem restrictEntries_full (u : (ι → K) ≃ₗ[K] (Fin a → E))
    (v : (κ → K) ≃ₗ[K] (Fin b → E)) (M : Matrix (Fin a) (Fin b) E)
    (h : Function.Injective (restrictEntries u v M).mulVec) :
    Function.Injective M.mulVec := by
  intro x y he
  obtain ⟨x,rfl⟩ := v.surjective x
  obtain ⟨y,rfl⟩ := v.surjective y
  rw [← restrictEntries_mulVec u v M,← restrictEntries_mulVec u v M] at he
  exact congrArg v (h (u.injective he))

private theorem commute_smul (t : PowerBasis K E) (g : (Fin b → E) →ₗ[K] (Fin a → E))
    (h : ∀ x,g (t.gen • x) = t.gen • g x) (c : E) (x : Fin b → E) :
    g (c • x) = c • g x := by
  obtain ⟨p,rfl⟩ := t.exists_eq_aeval' c
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp only [aeval_C,algebraMap_smul,map_smul]
  | add p q hp hq => rw [map_add,add_smul,map_add,hp,hq,add_smul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,mul_smul,ih,h,mul_smul]

variable [Fintype ι]

theorem restrictEntries_range (u : (ι → K) ≃ₗ[K] (Fin a → E))
    (v : (κ → K) ≃ₗ[K] (Fin b → E)) (t : PowerBasis K E)
    (hu : ∀ x,u (B *ᵥ x) = t.gen • u x)
    (hv : ∀ x,v (C *ᵥ x) = t.gen • v x) :
    LinearMap.range (restrictEntries u v) = LinearMap.ker (sylvester B C) := by
  ext1 Z
  change (∃ M, restrictEntries u v M = Z) ↔ Z * C - B * Z = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨M,rfl⟩
    apply Matrix.mulVec_injective
    funext x
    apply u.injective
    rw [← mulVec_mulVec,← mulVec_mulVec,hu,restrictEntries_mulVec,restrictEntries_mulVec,
      hv,Matrix.mulVec_smul]
  · intro h
    let g := u.toLinearMap ∘ₗ Z.toLin' ∘ₗ v.symm.toLinearMap
    have hg (x) : g (t.gen • x) = t.gen • g x := by
      obtain ⟨x,rfl⟩ := v.surjective x
      change u (Z *ᵥ v.symm (t.gen • v x)) = t.gen • u (Z *ᵥ v.symm (v x))
      rw [← hv,v.symm_apply_apply,v.symm_apply_apply,mulVec_mulVec,h,← mulVec_mulVec,hu]
    let G : (Fin b → E) →ₗ[E] (Fin a → E) :=
      { toFun := g, map_add' := g.map_add, map_smul' := commute_smul t g hg }
    refine ⟨LinearMap.toMatrix' G,Matrix.mulVec_injective ?_⟩
    funext x
    apply u.injective
    rw [restrictEntries_mulVec,LinearMap.toMatrix'_mulVec]
    change u (Z *ᵥ v.symm (v x)) = _
    rw [v.symm_apply_apply]

end
end Matrices.Prescribed
