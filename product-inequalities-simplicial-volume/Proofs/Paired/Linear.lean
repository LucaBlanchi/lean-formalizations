module
public import Proofs.Paired.Induction
public import Proofs.Upper
@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

open Finset Chain
variable {K : Family} {n : ℕ}

lemma transfer {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : C K (n+1) →ₗ[ℝ] E) (D : ℝ)
    (base : ∀ m x, glued K n m x → bd K n x = 0 → ‖L x‖ ≤ D * m)
    (x : C K (n+1)) (hx : bd K n x = 0) : ‖L x‖ ≤ D * ‖x‖ := by
  refine induction_on_cycles (fun y d => ‖L y‖ ≤ D * d) (by simp) ?_ base x hx
  intro u v d r c hc hu hv
  rw [map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg hc.le,mul_add,mul_left_comm D c]
  exact add_le_add hu (mul_le_mul_of_nonneg_left hv hc.le)

lemma glued_norm {m : ℕ} {x : C K (n+1)} (h : glued K n m x) : ‖x‖ ≤ m := by
  obtain ⟨a,e,he,rfl,_⟩ := h
  refine (norm_sum_le _ _).trans ?_
  have hi (i) : ‖((1:ℝ) * e i) • basis (a i)‖ = 1 := by
    rcases he i with hh|hh <;> simp [hh]
  simpa only [hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
    le_refl (∑ i, ‖((1:ℝ) * e i) • basis (a i)‖)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

def productMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ) :
    C (singular X) (p+1) →ₗ[ℝ] C (singular Y) (q+1) →ₗ[ℝ]
      C (singular (X × Y)) (p+q+1) ⧸ LinearMap.range (bd (singular (X × Y)) (p+q+1)) :=
  let L := (LinearMap.range (bd (singular (X × Y)) (p+q+1))).mkQ.comp
    (together X Y (p+q+1))
  LinearMap.compRight _ L |>.comp (cross (singular X) (singular Y) p q)

end ProductVolume.Singular.Paired
