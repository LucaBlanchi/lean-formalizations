module

public import Proofs.Folding
public import Proofs.Matching

@[expose] public section
open Equiv
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

theorem norm_rest_le {K : Family} {k : ℕ} (f : Fin k → Fin n) (x : C K n) :
    ‖rest K f x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using Chain.bound (f := rest K f) (K := 1) (fun _ => by simp) x

theorem swap_succAbove_first (n : ℕ) :
    (⇑(swap (0 : Fin (n+3)) 1) ∘ (0 : Fin (n+3)).succAbove) = (1 : Fin (n+3)).succAbove := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change swap (0 : Fin (n+3)) 1 1 = 0
    exact swap_apply_right _ _
  | succ i =>
    rw [Function.comp_apply,Fin.succAbove_of_le_castSucc _ _ (by exact Nat.zero_le _)]
    rw [Fin.succAbove_of_le_castSucc _ _ (by exact Nat.succ_pos _)]
    exact swap_apply_of_ne_of_ne (by exact Fin.succ_ne_zero _) (by
      change i.succ.succ ≠ (0 : Fin (n+2)).succ
      exact fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))

/-- A real singular chain whose zeroth face vanishes is the zeroth face
of a chain skew in the first two vertices, of exactly the same ℓ¹ norm. -/
theorem skew_lift (x : C (singular X) (n+2))
    (hx : rest (singular X) (0 : Fin (n+2)).succAbove x = 0) :
    ∃ z : C (singular X) (n+3),
      rest (singular X) (0 : Fin (n+3)).succAbove z = x ∧
      rest (singular X) (swap 0 1) z = -z ∧ ‖z‖ = ‖x‖ := by
  classical
  let g (i j : C(Delta (n+2),X)) : C (singular X) (n+3) :=
    if h : edge i = edge j then basis (glue i j h) else 0
  obtain ⟨z,l,r,b⟩ := match_faces edge x hx (rest (singular X) (0 : Fin (n+3)).succAbove)
      (rest (singular X) (1 : Fin (n+3)).succAbove) g
      (fun i j h => by unfold g; rw [dite_eq_left h,rest_basis,glue_left])
      (fun i j h => by unfold g; rw [dite_eq_left h,rest_basis,glue_right])
      (fun i j => by unfold g; split <;> simp)
  let s := swap (0 : Fin (n+3)) 1
  let w := (2:ℝ)⁻¹ • (z - rest (singular X) s z)
  have he : rest (singular X) (0 : Fin (n+3)).succAbove w = x := by
    unfold w s
    rw [map_smul,map_sub,l,rest_comp,swap_succAbove_first,r,sub_neg_eq_add,←two_smul ℝ,
      inv_smul_smul₀ (by norm_num)]
  have hw := norm_rest_le (0 : Fin (n+3)).succAbove w
  rw [he] at hw
  refine ⟨w,he,?_,le_antisymm ?_ hw⟩
  · have h : (⇑s ∘ ⇑s) = id := by funext j; simp [s]
    have i : rest (singular X) (id : Fin (n+3) → _) = LinearMap.id := by
      apply lin_ext
      intro y
      rw [rest_basis,LinearMap.id_apply,(singular X).identity]
    unfold w
    rw [map_smul,map_sub,rest_comp,h,i,LinearMap.id_apply,←smul_neg,neg_sub]
  · unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),inv_mul_le_iff₀ (by norm_num)]
    exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add b ((norm_rest_le s z).trans b))

end
end ProductVolume.Singular
