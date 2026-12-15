module

public import Matrices.AdelicAdditiveLayerSplit
public import Matrices.LIntegralFiniteProduct

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
local notation "A" => AdeleRing (𝓞 K) K
local notation "φ" => algebraMap K A

abbrev BlockTest (m : Fin r → ℕ) (K : Type*) [Field K] [NumberField K] :=
  ∀ i j, RectAdelic K (m i) (m j) → ℝ≥0∞

def shortPairs (r d : ℕ) := Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2 ∧ ij.2.val-ij.1.val<d)
def longPairs (r d : ℕ) := Finset.univ.filter (fun ij : Fin r × Fin r => 2 ≤ ij.2.val-ij.1.val ∧ ij.2.val-ij.1.val<d)

def shortTest (d : ℕ) (f : BlockTest m K) (N : BlockFamily m A) :=
  ∏ ij ∈ shortPairs r d, f ij.1 ij.2 (N ij.1 ij.2)

def shortTheta (Z : BlockFamily m K) (d : ℕ) (f : BlockTest m K) :=
  ∫⁻ u in adelicUnipotentCell K m, ∑' z : Truncated Z d,
    shortTest d f (upperConj (mapBlocks φ z.val) u) ∂adelicUnipotentHaar K m

def longCost (d : ℕ) (f : BlockTest m K) :=
  ∏ ij ∈ longPairs r d, ∫⁻ x, f ij.1 ij.2 x ∂rectHaar K (m ij.1) (m ij.2)

theorem shortTest_congr (d : ℕ) (f : BlockTest m K) (N P : BlockFamily m A)
    (he : ∀ i j : Fin r, i ≤ j → j.val-i.val < d → N i j = P i j) :
    shortTest d f N = shortTest d f P := by
  apply Finset.prod_congr rfl
  intro ij hij
  rw [he _ _ (Finset.mem_filter.mp hij).2.1.le (Finset.mem_filter.mp hij).2.2]

theorem shortTest_measurable (d : ℕ) (f : BlockTest m K) (hf : ∀ i j, Measurable (f i j))
    (M : BlockFamily m A) :
    Measurable (fun u : blockUnipotent m A => shortTest d f (upperConj M u)) := by
  apply Finset.measurable_prod
  intro ij _
  apply (hf ij.1 ij.2).comp (f := fun u => upperConj M u ij.1 ij.2)
  apply Measurable.of_eval_matrix
  intro j k
  let g (u : blockUnipotent m A) := u.val.inv * flattenBlock M * u.val.val
  have hc : Continuous g :=
    (((Units.continuous_val.comp continuous_inv).comp continuous_subtype_val).mul
      continuous_const).mul (Units.continuous_val.comp continuous_subtype_val)
  exact ((continuous_apply_apply (⟨ij.1,j⟩ : BlockIndex m)
    (⟨ij.2,k⟩ : BlockIndex m)).comp hc).measurable

theorem prod_next_layer {n h : ℕ} (u : Fin (n+h+2) × Fin (n+h+2) → ℝ≥0∞)
    (p : Fin (n+h+2) × Fin (n+h+2) → Prop) [DecidablePred p]
    (hp : ∀ i j : Fin (n+h+2), j.val-i.val=h+2 → p (i,j)) :
    (∏ ij ∈ Finset.univ.filter (fun ij => p ij ∧ ij.2.val-ij.1.val < h+2+1), u ij) =
      (∏ ij ∈ Finset.univ.filter (fun ij => p ij ∧ ij.2.val-ij.1.val < h+2), u ij) *
      ∏ i : Fin n, u (windowL h i.castSucc,windowR h i.succ) := by
  let s := Finset.univ.filter (fun ij => p ij ∧ ij.2.val-ij.1.val < h+2+1)
  let q := fun ij : Fin (n+h+2) × Fin (n+h+2) => ij.2.val-ij.1.val < h+2
  rw [← Finset.prod_filter_mul_prod_filter_not s q]
  congr 1
  · apply Finset.prod_congr _ (by intros; rfl)
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,s,q]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,Nat.lt_succ_of_lt h.2⟩,h.2⟩
  · symm
    apply Finset.prod_bij (fun i _ => (windowL h i.castSucc,windowR h i.succ))
    · intro i _
      have he : (windowR h i.succ).val-(windowL h i.castSucc).val=h+2 := by simp [windowR,windowL];omega
      simp only [s,q,Finset.mem_filter,Finset.mem_univ,true_and,hp _ _ he,he]
      omega
    · intro i _ j _ he
      exact Fin.ext (congrArg (fun z : Fin (n+h+2) × Fin (n+h+2) => z.1.val) he)
    · rintro ⟨i,j⟩ hij
      simp only [s,q,Finset.mem_filter,Finset.mem_univ,true_and] at hij
      obtain ⟨k,rfl,rfl⟩ := window_pair i j (by omega)
      exact ⟨k,Finset.mem_univ _,rfl⟩
    · intros; rfl

end
end Matrices.Prescribed
