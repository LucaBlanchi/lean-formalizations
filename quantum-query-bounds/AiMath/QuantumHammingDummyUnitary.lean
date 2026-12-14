module

public import AiMath.QuantumHammingControlledQuery

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

noncomputable def hammingDummyAction {σ : Type*} [Fintype σ]
    (U : EuclideanSpace ℂ σ≃ₗᵢ[ℂ]EuclideanSpace ℂ σ)
    (v : EuclideanSpace ℂ (Option σ)) : EuclideanSpace ℂ (Option σ) :=
  WithLp.toLp 2 (fun p=>match p with
    | none=>v.ofLp none
    | some a=>(U (WithLp.toLp 2 (fun s=>v.ofLp (some s)))).ofLp a)

/-- Add one fixed dummy direction without altering the unitary on the
original space. This supplies the missing empty-down endpoint. -/
noncomputable def hammingDummyUnitary {σ : Type*} [Fintype σ]
    (U : EuclideanSpace ℂ σ≃ₗᵢ[ℂ]EuclideanSpace ℂ σ) :
    EuclideanSpace ℂ (Option σ)≃ₗᵢ[ℂ]EuclideanSpace ℂ (Option σ) where
  toLinearEquiv :=
    { toFun:=hammingDummyAction U
      invFun:=hammingDummyAction U.symm
      left_inv:=by
        intro v
        ext p
        cases p with
        | none=>rfl
        | some a=>
          change (U.symm (U (WithLp.toLp 2 (fun s=>v.ofLp (some s))))).ofLp a=v.ofLp (some a)
          rw [U.symm_apply_apply]
      right_inv:=by
        intro v
        ext p
        cases p with
        | none=>rfl
        | some a=>
          change (U (U.symm (WithLp.toLp 2 (fun s=>v.ofLp (some s))))).ofLp a=v.ofLp (some a)
          rw [U.apply_symm_apply]
      map_add':=by
        intro v w
        ext p
        cases p with
        | none=>rfl
        | some a=>
          change (U ((WithLp.toLp 2 (fun s=>v.ofLp (some s)))+
            (WithLp.toLp 2 (fun s=>w.ofLp (some s))))).ofLp a=_
          rw [map_add]
          rfl
      map_smul':=by
        intro k v
        ext p
        cases p with
        | none=>rfl
        | some a=>
          change (U (k •WithLp.toLp 2 (fun s=>v.ofLp (some s)))).ofLp a=_
          rw [map_smul]
          rfl }
  norm_map':=by
    intro v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_option,Fintype.sum_option]
    change ‖v.ofLp none‖^2+(∑a,‖(U (WithLp.toLp 2 (fun s=>v.ofLp (some s)))).ofLp a‖^2)=
      ‖v.ofLp none‖^2+(∑a,‖v.ofLp (some a)‖^2)
    congr 1
    have h := congrArg (fun t : ℝ=>t^2) (U.norm_map (WithLp.toLp 2 (fun s=>v.ofLp (some s))))
    simpa only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h

 theorem hammingDummyUnitary_none {σ : Type*} [Fintype σ]
    (U : EuclideanSpace ℂ σ≃ₗᵢ[ℂ]EuclideanSpace ℂ σ)
    (v : EuclideanSpace ℂ (Option σ)) : (hammingDummyUnitary U v).ofLp none=v.ofLp none := rfl

#print axioms hammingDummyUnitary_none
end AiMath.Quantum
