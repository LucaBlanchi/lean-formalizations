module

public import Proofs.Cross

@[expose] public section
open Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {p q n : ℕ}

def canonical (p q n : ℕ) : Path (p+1) (q+1) n := fun i =>
  (⟨min i.val p,by omega⟩,⟨min (i.val-p) q,by omega⟩)

theorem canonical_zero (q : ℕ) : canonical 0 q (q+1) = fun i => (0,i) := by
  funext i
  apply Prod.ext <;> apply Fin.ext <;> simp [canonical]; omega

theorem canonical_left (p q n : ℕ) :
    pathX (canonical p q n) = canonical (p+1) q (n+1) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply Prod.ext <;> apply Fin.ext <;> simp [pathX,canonical]
  · apply Prod.ext <;> apply Fin.ext <;> simp [pathX,canonical]

theorem canonical_front (p q : ℕ) :
    Prod.fst ∘ canonical p q (p+q+1) ∘ front p q = id := by
  funext i; apply Fin.ext
  simp [canonical]; omega

theorem canonical_back (p q : ℕ) :
    Prod.snd ∘ canonical p q (p+q+1) ∘ back p q = id := by
  funext i; apply Fin.ext
  simp [canonical]; omega

theorem stair_origin (u : Box (p+1) (q+1) (n+1) →ₗ[ℝ] ℝ)
    (hu : ∀ f : Path (p+1) (q+1) (n+1), f 0 = (0,0) → u (basis f) = 0) :
    u (stair (p+1) (q+1) (n+1)) = 0 := by
  cases n with
  | zero => rw [stair]; exact hu _ rfl
  | succ n =>
    have ex : u.comp (X p q (n+1)) = 0 := by
      refine lin_ext ?_
      intro f
      rw [LinearMap.comp_apply,X_basis]
      exact hu _ (by simp [pathX])
    have ey : u.comp (Y p q (n+1)) = 0 := by
      refine lin_ext ?_
      intro f
      rw [LinearMap.comp_apply,Y_basis]
      exact hu _ (by simp [pathY])
    rw [stair,map_add,map_smul,← LinearMap.comp_apply,ex,← LinearMap.comp_apply u,ey]
    simp

/-- Only the path with every horizontal step preceding every vertical step
can pair nontrivially against a normalized first cochain. -/
theorem stair_eval (p q n : ℕ) (h : n = p + q)
    (u : Box (p+1) (q+1) (n+1) →ₗ[ℝ] ℝ)
    (hu : ∀ f : Path (p+1) (q+1) (n+1), ∀ i j : Fin (n+1), i ≠ j →
      i.val ≤ p → j.val ≤ p → (f i).1 = (f j).1 → u (basis f) = 0) :
    u (stair (p+1) (q+1) (n+1)) = u (basis (canonical p q (n+1))) := by
  induction p generalizing n with
  | zero =>
    rw [Nat.zero_add] at h
    subst n
    rw [stair_y,canonical_zero]
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      have y : u (Y (p+1) q (n+1) (stair (p+2) q (n+1))) = 0 := by
        cases q with
        | zero => rw [stair.eq_2,map_zero,map_zero]
        | succ q =>
          refine stair_origin (u.comp (Y (p+1) (q+1) (n+1))) ?_
          intro f hf
          rw [LinearMap.comp_apply,Y_basis]
          refine hu _ 0 (Fin.succ 0) (by simp) (by simp) (by simp) ?_
          simp [pathY,hf]
      rw [stair,map_add,map_smul,y,smul_zero,add_zero,← LinearMap.comp_apply]
      refine (ih n (by omega) _ ?_).trans ?_
      · intro f i j hij hi hj he
        rw [LinearMap.comp_apply,X_basis]
        exact hu _ i.succ j.succ (by simpa) (by simpa) (by simpa) (by simp [pathX,he])
      · rw [LinearMap.comp_apply,X_basis,canonical_left]

end
end ProductVolume.Singular
