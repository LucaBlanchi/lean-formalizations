module

public import Proofs.SquarePf

@[expose] public section

namespace ProductVolume.Singular.Example

open Finset Chain Square Equiv
noncomputable section

abbrev V := Fin 5
def tab : V → V → ℤ :=
  ![![0, 2, 0,1,2], ![-2, 0, 0,1,1], ![0,0,0,0,0], ![-1,-1,0,0,2], ![-2,-1,0,-2,0]]
def area2 (i j k : V) := tab i j + tab j k - tab i k

set_option maxHeartbeats 800000 in
theorem test : (∀ i j k, |area2 i j k| ≤ 2) ∧ (∀ i j, tab i j = -tab j i) := by
  decide +kernel

abbrev X := standard V
def c : Co X 3 :=
  Finsupp.linearCombination ℝ (fun z : Fin 3 → V => (area2 (z 0) (z 1) (z 2) : ℝ) / 2)

theorem val (z : Fin 3 → V) :
    c (basis z) = (area2 (z 0) (z 1) (z 2) : ℝ) / 2 := by
  unfold c basis
  rw [Finsupp.linearCombination_single,one_smul]

theorem unit : BoundedBy c 1 := by
  intro z
  rw [val,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    one_mul,← Int.cast_abs]
  exact_mod_cast test.1 _ _ _

theorem closed : Closed c := by
  have E : c.comp (bd X 3) = 0 := by
    apply lin_ext;intro z
    rw [LinearMap.comp_apply,bd_basis,map_sum,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_one]
    simp only [map_smul,smul_eq_mul]
    erw [val,val,val,val]
    change (-1:ℝ)^0 * ((area2 (z 1) (z 2) (z 3):ℝ) / 2) +
      ((-1:ℝ)^1 * ((area2 (z 0) (z 2) (z 3):ℝ) / 2) +
      ((-1:ℝ)^2 * ((area2 (z 0) (z 1) (z 3):ℝ) / 2) +
       (-1:ℝ)^3 * ((area2 (z 0) (z 1) (z 2):ℝ) / 2))) = 0
    simp only [area2,Int.cast_add,Int.cast_sub]
    ring
  exact fun z => DFunLike.congr_fun E z

theorem swap_area (z : Fin 3 → V) (i j : Fin 3) (ne : i ≠ j) :
    c (basis (z ∘ swap i j)) = -c (basis z) := by
  rw [val,val]
  have E : area2 (z (swap i j 0)) (z (swap i j 1)) (z (swap i j 2)) =
      -area2 (z 0) (z 1) (z 2) := by
    fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
    all_goals
      simp only [area2,swap_apply_def]
      norm_num
      linarith [test.2 (z 0) (z 1),test.2 (z 0) (z 2),test.2 (z 1) (z 2)]
  simp only [Function.comp_apply,E,Int.cast_neg,neg_div]

theorem already : alternating c = c := by
  apply lin_ext;intro z
  rw [alternating,LinearMap.comp_apply,alt_basis,map_smul,map_sum,smul_eq_mul]
  have H := signed_average (fun σ : Perm (Fin 3) => c (basis (z ∘ σ)))
    (fun σ i j ne => swap_area (z ∘ σ) i j ne)
  simp only [map_smul,smul_eq_mul]
  exact (congrArg (fun x => (mass 3)⁻¹*x) H).trans (inv_mul_cancel_left₀ (mass_pos 3).ne' _)

theorem witness :
    ∃ (f : Co (standard (Fin 5)) 3), Closed f ∧ BoundedBy f 1 ∧
      alternating (internal (alternating f) (alternating f)) (basis (id : V → V)) = 5/12 := by
  refine ⟨c,closed,unit,?_⟩
  rw [canonical_square closed]
  simp only [area,pf,tri,already,X,standard,Function.id_comp]
  erw [val,val,val,val,val,val]
  norm_num [area2,tab,V]

end
end ProductVolume.Singular.Example
