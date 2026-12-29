module

public import Proofs.Tables

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {p q n : ℕ}

def lin (g : Path p q n → ℝ) : Box p q n →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ g

@[simp] theorem lin_basis (g : Path p q n → ℝ) (u : Path p q n) :
    lin g (basis u) = g u := by
  unfold lin basis
  rw [Finsupp.linearCombination_single,one_smul]

theorem norm_X_le (x : Box p (q+1) n) : ‖X p q n x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using Chain.bound (f := X p q n) (K := 1) (fun u => by rw [X_basis,norm_basis]) x

theorem norm_Y_le (x : Box (p+1) q n) : ‖Y p q n x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using Chain.bound (f := Y p q n) (K := 1) (fun u => by rw [Y_basis,norm_basis]) x

theorem stair_count (p q n : ℕ) (e : n = p+q) :
    ‖stair (p+1) (q+1) (n+1)‖ ≤ (n.choose p : ℝ) := by
  induction n generalizing p q with
  | zero =>
    have : p = 0 := by omega
    subst p
    rw [stair,norm_basis];simp
  | succ n ih =>
    cases p with
    | zero =>
      simp only [Nat.zero_add] at e
      subst q
      rw [stair_y,norm_basis]
      simp
    | succ p =>
      cases q with
      | zero =>
        have ep : p = n := by omega
        subst p
        rw [stair_x,norm_basis];simp
      | succ q =>
        rw [stair,Nat.choose_succ_succ,Nat.cast_add]
        refine (norm_add_le _ _).trans (add_le_add
          ((norm_X_le _).trans (ih _ _ (by omega))) ?_)
        rw [norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact (norm_Y_le _).trans (ih _ _ (by omega))

def anchor (p : ℕ) : Fin (p+2) → Fin (p+3) := Fin.succ ∘ swap 0 1

@[simp] theorem anchor_first (p : ℕ) : anchor p 0 = 2 := by
  rw [anchor,Function.comp_apply,swap_apply_left];rfl

def readHalf (g : Path (p+3) q n → ℝ) : Box (p+2) q n →ₗ[ℝ] ℝ :=
  lin (fun u => g (reindexRows (anchor p) u))

@[simp] theorem half_basis (g : Path (p+3) q n → ℝ) (u : Path (p+2) q n) :
    readHalf g (basis u) = g (reindexRows (anchor p) u) := lin_basis _ _

theorem half_Y (g : Path (p+3) (q+1) (n+1) → ℝ) (z : Box (p+2) q n) :
    readHalf g (Y (p+1) q n z) = readHalf (fun u => g (fresh 2 u)) z := by
  have E : (readHalf g).comp (Y (p+1) q n) = readHalf (fun u => g (fresh 2 u)) := by
    refine lin_ext ?_
    intro u
    rw [LinearMap.comp_apply,Y_basis,half_basis,half_basis]
    congr 1
    funext j
    cases j using Fin.cases <;> simp [pathY,reindexRows]
  exact DFunLike.congr_fun E z

theorem Table.grow {T η : ℝ} (t : 0 ≤ T) (e : n = p+1+q)
    {g : Path (p+3) (q+2) (n+2) → ℝ} (h : Table g T)
    (ih : |readHalf (fun u => g (fresh 2 u)) (stair (p+2) (q+1) (n+1))| ≤
      ((n.choose (p+1) : ℝ) - η) * T) :
    |readHalf g (stair (p+2) (q+2) (n+2))| ≤ (((n+1).choose (p+1) : ℝ) - η) * T := by
  have hb : ∀ u, ‖readHalf g (basis u)‖ ≤ T := fun u => by
    rw [half_basis,Real.norm_eq_abs]; exact h.bound _
  have hx := (Chain.bound hb (X (p+1) (q+1) (n+1) (stair (p+1) (q+2) (n+1)))).trans
    (mul_le_mul_of_nonneg_left ((norm_X_le _).trans (stair_count p (q+1) n (by omega))) t)
  rw [Real.norm_eq_abs] at hx
  rw [stair,map_add,map_smul,smul_eq_mul,half_Y,Nat.choose_succ_succ,Nat.cast_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  linarith only [hx,ih]

end
end ProductVolume.Singular
