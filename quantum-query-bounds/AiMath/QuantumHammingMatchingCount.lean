module

public import AiMath.QuantumHammingMatchingInsert
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
set_option maxHeartbeats 1000000

noncomputable instance extensionFintype (n j : ℕ) : Fintype (Extension n j) :=
  Fintype.ofFinite (Extension n j)

noncomputable def lambdaZ (n j : ℕ) (z : Fin n→ℝ) : ℝ :=by
  classical
  exact ∑M : Layer n j,(weight z M.val)^2

noncomputable def Lambda (n j : ℕ) (x : Fin n→Bool) : ℝ :=lambdaZ n j (sign x)

 theorem lambdaZ_nonneg (n j : ℕ) (z : Fin n→ℝ) : 0≤lambdaZ n j z := by
  classical
  exact Finset.sum_nonneg fun _ _=>sq_nonneg _

 theorem lambdaZ_zero (n : ℕ) (z : Fin n→ℝ) : lambdaZ n 0 z=1 := by
  classical
  let M0 : Layer n 0:=⟨⟨∅,by simp⟩,rfl⟩
  have huniq (M : Layer n 0) : M=M0 := by
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.card_eq_zero.mp M.property
  unfold lambdaZ
  calc
    _ = (weight z M0.val)^2 :=by
      apply Fintype.sum_eq_single M0
      intro M hM
      exact (hM (huniq M)).elim
    _ = 1 :=by simp [weight,M0]

 theorem Lambda_zero (n : ℕ) (x : Fin n→Bool) : Lambda n 0 x=1 :=lambdaZ_zero n (sign x)

/-- Every larger matching has exactly one predecessor for each of its edges.
The bijection is genuine and independent of the signed weight. -/
theorem extension_weight_doublecount (n j : ℕ) (z : Fin n→ℝ) :
    (∑p : Extension n j,
      (weight z (insertEdge p.val.1.val p.val.2 p.property))^2)=
      ((j+1:ℕ):ℝ)*lambdaZ n (j+1) z := by
  classical
  let e:=extensionDeletionEquiv n j
  let d:=Equiv.subtypeProdEquivSigmaSubtype
    (fun (M : Layer n (j+1)) (e : Edge n)=>e∈M.val.val)
  calc
    _ = ∑p : Deletion n j,(weight z p.val.1.val)^2 :=by
      exact e.sum_comp (fun p : Deletion n j=>(weight z p.val.1.val)^2)
    _ = ∑p : (M : Layer n (j+1))×{e : Edge n // e∈M.val.val},
        (weight z p.1.val)^2 :=by
      exact Fintype.sum_equiv d _ _ (fun _=>rfl)
    _ = ∑M : Layer n (j+1),∑_e : {e : Edge n // e∈M.val.val},
        (weight z M.val)^2 :=by rw [Fintype.sum_sigma]
    _ = ∑M : Layer n (j+1),((j+1:ℕ):ℝ)*(weight z M.val)^2 :=by
      apply Finset.sum_congr rfl
      intro M _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,M.property]
    _ = _ :=by rw [←Finset.mul_sum];rfl

#print axioms support_card
#print axioms layer_residual_card
#print axioms extensionDeletionEquiv
#print axioms extension_weight_doublecount
#print axioms lambdaZ_zero
end AiMath.Quantum.Hamming
