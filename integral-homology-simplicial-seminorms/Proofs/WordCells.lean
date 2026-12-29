module

public import Proofs.WordCost

@[expose] public section

namespace ZeroSeminorm.Words

open Digits

noncomputable section

variable {G : Type} [Group G]

def edge (x : G) : Chains ℤ G 1 := simplex ℤ ![1,x]
def cell (x y : G) : Chains ℤ G 2 := simplex ℤ ![1,x,x*y]
def prism (x y z : G) : Chains ℤ G 3 := simplex ℤ ![1,x,x*y,x*y*z]

theorem edge_single (x : Fin 1 → G) : edge (x 0) = Finsupp.single x 1 := by
  rw [edge,show ![(1:G),x 0] = Bar.unitTuple x by ext i;fin_cases i <;> rfl,simplex_unit]

theorem cell_single (x : Fin 2 → G) : cell (x 0) ((x 0)⁻¹*x 1) = Finsupp.single x 1 := by
  rw [cell,mul_inv_cancel_left,show ![(1:G),x 0,x 1] = Bar.unitTuple x by
    ext i;fin_cases i <;> rfl,simplex_unit]

theorem edge_boundary (x : G) : lower G ℤ 0 (edge x) = 0 := by
  rw [edge,lower_simplex,Fin.sum_univ_two]
  have h (t : Fin 1 → G) : simplex ℤ t = Finsupp.single (fun _ => (1:G)) 1 := by
    rw [simplex];congr 1;ext i;exact Fin.elim0 i
  simp [h]

theorem cell_boundary (x y : G) : lower G ℤ 1 (cell x y) = edge y - edge (x*y) + edge x := by
  have E : simplex ℤ (![1,x,x*y] ∘ (0 : Fin 3).succAbove) = edge y := by
    unfold edge
    rw [← simplex_inv x ![(1:G),y]]
    congr 1
    ext i
    fin_cases i
    · exact (mul_one x).symm
    · rfl
  rw [cell,lower_simplex,Fin.sum_univ_three,E]
  norm_num [sub_eq_add_neg]
  unfold edge
  simp only [show ![1,x,x*y] ∘ (1 : Fin 3).succAbove = ![1,x*y] by
    ext i;fin_cases i <;> rfl,
    show ![1,x,x*y] ∘ (2 : Fin 3).succAbove = ![1,x] by
      ext i;fin_cases i <;> rfl]

theorem prism_boundary (x y z : G) :
    lower G ℤ 2 (prism x y z) = cell y z - cell (x*y) z + cell x (y*z) - cell x y := by
  have E : simplex ℤ (![1,x,x*y,x*y*z] ∘ (0 : Fin 4).succAbove) = cell y z := by
    unfold cell
    rw [← simplex_inv x ![(1:G),y,y*z]]
    congr 1
    ext i
    fin_cases i
    · exact (mul_one x).symm
    · rfl
    · exact mul_assoc x y z
  rw [prism,lower_simplex,Fin.sum_univ_four,E]
  norm_num [sub_eq_add_neg]
  unfold cell
  rw [← mul_assoc x y z]
  simp only [show ![1,x,x*y,x*y*z] ∘ (1 : Fin 4).succAbove = ![1,x*y,x*y*z] by
    ext i;fin_cases i <;> rfl,
    show ![1,x,x*y,x*y*z] ∘ (2 : Fin 4).succAbove = ![1,x,x*y*z] by
      ext i;fin_cases i <;> rfl,
    show ![1,x,x*y,x*y*z] ∘ (3 : Fin 4).succAbove = ![1,x,x*y] by
      ext i;fin_cases i <;> rfl]

def quotientMap (G : Type) [Group G] (n : ℕ) := (LinearMap.range (lower G ℤ n)).mkQ

def Homology (G : Type) [Group G] (n : ℕ) :=
  Submodule.map (quotientMap G (n+1)) (LinearMap.ker (lower G ℤ n))

theorem lower_squared (n : ℕ) (x : Chains ℤ G (n+2)) :
    lower G ℤ n (lower G ℤ (n+1) x) = 0 := by
  have h : real (lower G ℤ n (lower G ℤ (n+1) x)) = 0 := by rw [border_real,border_real,Bar.bd_bd]
  apply Finsupp.ext
  intro i
  simpa [real] using DFunLike.congr_fun (show
    Finsupp.mapRange (fun c : ℤ => (c:ℝ)) (by simp) (lower G ℤ n (lower G ℤ (n+1) x)) =
    (0 : (Fin n → G) →₀ ℝ) from h) i

theorem quotient_bd {n : ℕ} (x : Chains ℤ G (n+1)) :
    quotientMap G n (lower G ℤ n x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

end
end ZeroSeminorm.Words
