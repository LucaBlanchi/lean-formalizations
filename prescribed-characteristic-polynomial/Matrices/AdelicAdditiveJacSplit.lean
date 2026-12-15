module

public import Matrices.AdelicAdditivePhysicalBlock

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {r : ℕ} {m : Fin (r+1) → ℕ}

theorem upper_prod_split (f : Fin (r+1) → Fin (r+1) → ℝ≥0∞) :
    (∏ p : UpperPair (r+1), f p.val.1 p.val.2) =
      (∏ i : Fin r, f i.castSucc i.succ) *
        ∏ ij ∈ longPairs (r+1) (r+1+1), f ij.1 ij.2 := by
  let p := fun ij : UpperPair (r+1) => ij.val.2.val=ij.val.1.val+1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  congr 1
  · symm
    apply Finset.prod_bij (fun i _ => (⟨(i.castSucc,i.succ),by simp⟩ : UpperPair (r+1)))
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · intro i _ j _ he
      exact Fin.ext (congrArg (fun q : UpperPair (r+1) => q.val.1.val) he)
    · rintro ⟨⟨i,j⟩,hij⟩ hp
      have H : j.val=i.val+1 := (Finset.mem_filter.mp hp).2
      exact ⟨⟨i.val,by omega⟩,Finset.mem_univ _,Subtype.ext (Prod.ext rfl (Fin.ext H.symm))⟩
    · intros; rfl
  · apply Finset.prod_bij (fun ij _ => ij.val)
    · intro ij hij
      have h := ij.property
      have h' : ij.val.2.val ≠ ij.val.1.val+1 := (Finset.mem_filter.mp hij).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
    · intro i _ j _ he
      exact Subtype.ext he
    · rintro ⟨i,j⟩ hij
      have h : 2 ≤ j.val-i.val := (Finset.mem_filter.mp hij).2.1
      exact ⟨⟨(i,j),by change i < j;omega⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,show j.val ≠ i.val + 1 by omega⟩,rfl⟩
    · intros; rfl

theorem physical_split_le (g : Layers m) (T : ℝ) (C b : Fin r → ℝ≥0∞)
    (hc : ∀ i : Fin r, physicalJac (g i.castSucc) (g i.succ) * C i ≤
      ENNReal.ofReal (2*T)^(m i.castSucc*m i.succ) * b i) :
    adelicJac m g * ((∏ i, C i) *
      longCost (r+1+1) (m:=m) (fun i j => physicalBlock (g i) (g j) T)) ≤
      ENNReal.ofReal (2*T)^(∑ p : UpperPair (r+1), m p.val.1 * m p.val.2) * ∏ i, b i := by
  let J := fun i j => physicalJac (g i) (g j)
  let t := fun i j => ENNReal.ofReal (2*T)^(m i*m j)
  change (∏ p : UpperPair (r+1), J p.val.1 p.val.2) * _ ≤ _
  rw [upper_prod_split J, ← Finset.prod_pow_eq_pow_sum, upper_prod_split t,
    longCost,mul_mul_mul_comm,mul_right_comm _ _ (∏ i, b i),← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact mul_le_mul' (Finset.prod_le_prod (fun i _ => hc i))
    (le_of_eq (Finset.prod_congr rfl fun ij _ => physicalJac_integral _ _ _))

end
end Matrices.Prescribed
