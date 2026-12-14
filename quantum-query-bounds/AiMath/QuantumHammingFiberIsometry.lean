module

public import AiMath.QuantumHammingSamplerOneQuery

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- A signed finite fiber map with unit mass on every fiber is an actual
linear isometry. Distinct fibers are disjoint by construction. -/
noncomputable def hammingFiberIsometry {A B : Type*} [Fintype A] [Fintype B]
    (label : A→Option B) (c : A→ℂ)
    (hc : ∀b,(∑a,if label a=some b then ‖c a‖^2 else 0)=1) :
    EuclideanSpace ℂ B→ₗᵢ[ℂ]EuclideanSpace ℂ A := by
  classical
  refine {toFun:=fun v=>WithLp.toLp 2 (fun a=>match label a with
      | none=>0 | some b=>c a*v.ofLp b),map_add':=?_,map_smul':=?_,norm_map':=?_}
  · intro v w
    ext a
    change (match label a with | none=>0 | some b=>c a*(v.ofLp b+w.ofLp b))=
      (match label a with | none=>0 | some b=>c a*v.ofLp b)+
      (match label a with | none=>0 | some b=>c a*w.ofLp b)
    cases h : label a <;> simp [mul_add]
  · intro k v
    ext a
    change (match label a with | none=>0 | some b=>c a*(k*v.ofLp b))=
      k*(match label a with | none=>0 | some b=>c a*v.ofLp b)
    cases h : label a <;> simp [mul_left_comm]
  · intro v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    change (∑a,‖(match label a with | none=>0 | some b=>c a*v.ofLp b)‖^2)=∑b,‖v.ofLp b‖^2
    have he (a : A) : ‖(match label a with | none=>0 | some b=>c a*v.ofLp b)‖^2=
        ∑b,if label a=some b then ‖c a‖^2*‖v.ofLp b‖^2 else 0 := by
      change ‖(match label a with | none=>0 | some b=>c a*v.ofLp b)‖^2=_
      cases h : label a with
      | none => simp [h]
      | some b => simp [h,norm_mul,mul_pow]
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    calc
      (∑a,if label a=some b then ‖c a‖^2*‖v.ofLp b‖^2 else 0)=
          (∑a,if label a=some b then ‖c a‖^2 else 0)*‖v.ofLp b‖^2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> simp
      _ = _ := by rw [hc b,one_mul]

 theorem hammingFiberIsometry_apply {A B : Type*} [Fintype A] [Fintype B]
    (label : A→Option B) (c : A→ℂ)
    (hc : ∀b,(∑a,if label a=some b then ‖c a‖^2 else 0)=1)
    (v : EuclideanSpace ℂ B) (a : A) :
    (hammingFiberIsometry label c hc v).ofLp a=
      match label a with | none=>0 | some b=>c a*v.ofLp b := rfl

/-- The coin flip on a fiber-coded finite space has a genuine fixed unitary
extension on the entire larger port space, including unused ports. -/
theorem hammingFiberUnitary_exists {A B : Type*} [Fintype A] [Fintype B]
    (label : A→Option B) (c : A→ℂ)
    (hc : ∀b,(∑a,if label a=some b then ‖c a‖^2 else 0)=1)
    (S : EuclideanSpace ℂ B≃ₗᵢ[ℂ]EuclideanSpace ℂ B) :
    ∃ U : EuclideanSpace ℂ A≃ₗᵢ[ℂ]EuclideanSpace ℂ A,
      ∀v,U (hammingFiberIsometry label c hc v)=hammingFiberIsometry label c hc (S v) :=
  hamming_unitary_lift_isometry (hammingFiberIsometry label c hc) S

#print axioms hammingFiberUnitary_exists
end AiMath.Quantum
