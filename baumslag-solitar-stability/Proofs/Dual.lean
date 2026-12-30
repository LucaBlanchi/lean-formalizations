module
public import Proofs.Singular

@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Matrix Unitary
open scoped Matrix

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]


/-- The trace pairing suffices for the obstruction. We only need a minorant
of the Schatten distances satisfying the two telescoping inequalities. -/
def dualDist (A B : unitary (Matrix X X ℂ)) : ℝ :=
  ⨆ W : unitary (Matrix X X ℂ), ‖(W.val*(A.val-B.val)).trace‖ / Fintype.card X

lemma dualBound (A B : unitary (Matrix X X ℂ)) (p : ℝ) (hp : 1 ≤ p) (W : unitary (Matrix X X ℂ)) :
    ‖(W.val*(A.val-B.val)).trace‖ / Fintype.card X ≤ schatten p A B :=
  (div_le_div_of_nonneg_right (traceLE _ W) (by positivity)).trans (meanLE p hp A B)

lemma dualAt (A B W : unitary (Matrix X X ℂ)) :
    ‖(W.val*(A.val-B.val)).trace‖ / Fintype.card X ≤ dualDist A B := by
  refine le_ciSup (f := fun V : unitary (Matrix X X ℂ) => ‖(V.val*(A.val-B.val)).trace‖ / Fintype.card X) ?_ W
  exact ⟨schatten 1 A B,Set.forall_mem_range.mpr (dualBound A B 1 le_rfl)⟩

lemma dualLE (A B : unitary (Matrix X X ℂ)) (p : ℝ) (hp : 1 ≤ p) : dualDist A B ≤ schatten p A B :=
  ciSup_le (dualBound A B p hp)

omit [Nonempty X] in
lemma dualDiag (A : unitary (Matrix X X ℂ)) : dualDist A A = 0 := by simp [dualDist]

omit [Nonempty X] in
lemma dualSym (A B : unitary (Matrix X X ℂ)) : dualDist A B = dualDist B A := by
  unfold dualDist
  congr 1
  funext W
  rw [← neg_sub B.val A.val,mul_neg,trace_neg,norm_neg]

lemma dualTri (A B C : unitary (Matrix X X ℂ)) : dualDist A C ≤ dualDist A B + dualDist B C := by
  refine ciSup_le fun W => ?_
  rw [← sub_add_sub_cancel A.val B.val C.val,mul_add,trace_add]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [add_div]
  exact add_le_add (dualAt A B W) (dualAt B C W)

lemma dualProduct (A B C D : unitary (Matrix X X ℂ)) :
    dualDist (A*B) (C*D) ≤ dualDist A C + dualDist B D := by
  refine (dualTri _ (C*B) _).trans (add_le_add ?_ ?_)
  · refine ciSup_le fun W => ?_
    change ‖(W.val*(A.val*B.val-C.val*B.val)).trace‖ / _ ≤ _
    rw [← sub_mul,← mul_assoc,trace_mul_comm,← mul_assoc]
    exact dualAt A C (B*W)
  · refine ciSup_le fun W => ?_
    change ‖(W.val*(C.val*B.val-C.val*D.val)).trace‖ / _ ≤ _
    rw [← mul_sub,← mul_assoc]
    exact dualAt B D (W*C)

omit [Nonempty X] in
lemma unitEntry (σ : Perm X) (i j : X) :
    (permU σ).val i j = if σ j = i then 1 else 0 := permEntry ℂ σ i j

section
variable {Y : Type} [Fintype Y] [Nonempty Y]
open Classical

lemma hammingLE (σ τ : Perm Y) :
    dist σ τ ≤ dualDist (permU σ) (permU τ) := by
  refine le_trans ?_ (dualAt _ _ (permU (σ⁻¹)))
  rw [mul_sub]
  have h (g : Perm Y) :
      (permU σ⁻¹).val * (permU g).val = (permU (σ⁻¹*g)).val := by rw [map_mul];rfl
  rw [h,h,inv_mul_cancel,map_one]
  have eq : ((1 : Matrix Y Y ℂ) - (permU (σ⁻¹*τ)).val).trace =
      (hammingDist σ τ : ℂ) := by
    unfold hammingDist
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    change (1 : Matrix Y Y ℂ) i i - (permU (σ⁻¹*τ)).val i i = _
    rw [unitEntry,Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_eq]
    by_cases h : σ i = τ i <;> simp [h,eq_comm]
  change dist σ τ ≤ ‖((1 : Matrix Y Y ℂ) - (permU (σ⁻¹*τ)).val).trace‖ / _
  rw [eq,Complex.norm_natCast]
  exact le_rfl

lemma localSchatten (σ τ : Perm Y) (p δ : ℝ) (hp : 1 ≤ p) (hδ : 0 < δ)
    (h : dist σ τ ≤ (δ / 2) ^ p) :
    schatten p (permU σ) (permU τ) ≤ δ := by
  have hp0 : 0 < p := by linarith
  have t := lpRank p hp (permU σ) (permU τ)
  have he : (((permU σ).val - (permU τ).val).rank:ℝ) ≤ hammingDist σ τ :=
    Nat.cast_le.mpr (rankUpper ℂ σ τ)
  have ht := t.trans (mul_le_mul_of_nonneg_right he (by positivity))
  unfold schatten
  calc
    _ ≤ (δ ^ p) ^ (1 / p) := by
      apply Real.rpow_le_rpow (div_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by positivity)) _ (by positivity)
      refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (Fintype.card Y : ℝ))).trans ?_
      rw [mul_div_right_comm]
      unfold dist at h
      refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^p)).trans ?_
      rw [← Real.mul_rpow (by positivity) (by positivity),div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    _ = _ := by rw [one_div,Real.rpow_rpow_inv hδ.le hp0.ne']
end
end BSStability
