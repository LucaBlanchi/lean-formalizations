module

public import AiMath.QuantumHammingFiberIsometry

@[expose] public section

/-! Normalization from the predecessor fiber size and squared coefficient norms. -/
namespace AiMath.Quantum
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Unit phases divided by sqrt(m) have the required per-port mass. This
identity is also valid at m=0; a nonempty normalized fiber needs m>0. -/
theorem hamming_unitPhase_invSqrt_norm (m : ℕ) (s : ℂ) (hs : ‖s‖^2=1) :
    ‖s*(((Real.sqrt (m:ℝ))⁻¹:ℝ):ℂ)‖^2=(m:ℝ)⁻¹ :=by
  rw [norm_mul,mul_pow,hs,one_mul]
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg m)]

/-- A fiber of m actual ports, each with squared mass 1/m, has unit mass.
The cardinality can be established by the insertion/deletion bijection. -/
theorem hamming_fiber_mass_of_card {A B : Type*} [Fintype A] [Fintype B]
    (label : A→Option B) (c : A→ℂ) (m : B→ℕ)
    (hm : ∀b,0<m b)
    (hcard : ∀b,(Finset.univ.filter (fun a=>label a=some b)).card=m b)
    (hnorm : ∀a b,label a=some b→‖c a‖^2=(m b:ℝ)⁻¹) :
    ∀b,(∑a,if label a=some b then ‖c a‖^2 else 0)=1 :=by
  classical
  intro b
  calc
    _ = ∑a : A,if label a=some b then (m b:ℝ)⁻¹ else 0 :=by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : label a=some b
      · rw [if_pos h,if_pos h,hnorm a b h]
      · rw [if_neg h,if_neg h]
    _ = (m b:ℝ)*(m b:ℝ)⁻¹ :=by
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,hcard]
    _ = 1 :=mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hm b)))

#print axioms hamming_unitPhase_invSqrt_norm
#print axioms hamming_fiber_mass_of_card
end AiMath.Quantum
