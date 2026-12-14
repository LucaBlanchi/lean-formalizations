module

public import AiMath.QuantumHammingMatchingCrossEdges
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

 theorem disjoint_endpoints_iff_residual {n : ℕ} (M : Matching n) (e : Edge n) :
    Disjoint (endpoints e) (support M)↔endpoints e⊆residual M :=by
  constructor
  · intro h i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp h hi⟩
  · intro h
    apply Finset.disjoint_left.mpr
    intro i hi hs
    exact (Finset.mem_sdiff.mp (h hi)).2 hs

 theorem weighted_residual_energy {n : ℕ} (x : Fin n→Bool) (M : Matching n) :
    (hWeight x M)^2*edgeEnergy x (residual M)=
      4*(((colorSet x false).card-M.val.card:ℕ):ℝ)*
        (((colorSet x true).card-M.val.card:ℕ):ℝ)*(hWeight x M)^2 :=by
  classical
  by_cases hc : Colorful x M
  · rw [edgeEnergy_eq,residual_color_card x M false hc,residual_color_card x M true hc]
    ring
  · rw [hWeight_zero_of_not_colorful x M hc]
    ring

 theorem extension_sum_split (n j : ℕ) (x : Fin n→Bool) :
    (∑p : Extension n j,(hWeight x (insertEdge p.val.1.val p.val.2 p.property))^2)=
      ∑M : Layer n j,(hWeight x M.val)^2*edgeEnergy x (residual M.val) :=by
  classical
  let d:=Equiv.subtypeProdEquivSigmaSubtype
    (fun (M : Layer n j) (e : Edge n)=>Disjoint (endpoints e) (support M.val))
  have he (M : Layer n j) :
      (∑e : {e : Edge n // Disjoint (endpoints e) (support M.val)},
        (hWeight x (insertEdge M.val e.val e.property))^2)=
        (hWeight x M.val)^2*edgeEnergy x (residual M.val) :=by
    have hs : (∑e : {e : Edge n // Disjoint (endpoints e) (support M.val)},
        (sign x e.val.val.1-sign x e.val.val.2)^2)=edgeEnergy x (residual M.val) :=by
      rw [←Finset.sum_subtype
        (Finset.univ.filter (fun e : Edge n=>Disjoint (endpoints e) (support M.val)))
        (fun _=>by simp) (fun e=>(sign x e.val.1-sign x e.val.2)^2)]
      rw [Finset.sum_filter]
      simp_rw [disjoint_endpoints_iff_residual]
      rfl
    calc
      _ = ∑e : {e : Edge n // Disjoint (endpoints e) (support M.val)},
          (hWeight x M.val)^2*(sign x e.val.val.1-sign x e.val.val.2)^2 :=by
        apply Finset.sum_congr rfl
        intro e _
        simp only [hWeight,weight_insertEdge,mul_pow]
        ring
      _ = (hWeight x M.val)^2*(∑e : {e : Edge n // Disjoint (endpoints e) (support M.val)},
          (sign x e.val.val.1-sign x e.val.val.2)^2) :=by rw [Finset.mul_sum]
      _ = _ :=by rw [hs]
  calc
    _ = ∑p : (M : Layer n j)×{e : Edge n // Disjoint (endpoints e) (support M.val)},
        (hWeight x (insertEdge p.1.val p.2.val p.2.property))^2 :=by
      exact Fintype.sum_equiv d _ _ (fun _=>rfl)
    _ = _ :=by rw [Fintype.sum_sigma];simp_rw [he]

/-- The normalization recurrence follows from actual finite insert/erase
counting and the exact number of unused bichromatic edges. -/
theorem Lambda_recurrence (n j : ℕ) (x : Fin n→Bool) :
    ((j+1:ℕ):ℝ)*Lambda n (j+1) x=
      4*(((colorSet x false).card-j:ℕ):ℝ)*
        (((colorSet x true).card-j:ℕ):ℝ)*Lambda n j x :=by
  classical
  calc
    _ = ∑p : Extension n j,(hWeight x (insertEdge p.val.1.val p.val.2 p.property))^2 :=by
      exact (extension_weight_doublecount n j (sign x)).symm
    _ = ∑M : Layer n j,(hWeight x M.val)^2*edgeEnergy x (residual M.val) :=
      extension_sum_split n j x
    _ = ∑M : Layer n j,4*(((colorSet x false).card-j:ℕ):ℝ)*
        (((colorSet x true).card-j:ℕ):ℝ)*(hWeight x M.val)^2 :=by
      apply Finset.sum_congr rfl
      intro M _
      simpa only [M.property] using weighted_residual_energy x M.val
    _ = _ :=by rw [←Finset.mul_sum];rfl

 theorem Lambda_pos (n j : ℕ) (x : Fin n→Bool)
    (hj : j≤min (colorSet x false).card (colorSet x true).card) : 0<Lambda n j x :=by
  induction j with
  | zero =>rw [Lambda_zero];norm_num
  | succ j ih =>
    have hj0 : j<(colorSet x false).card:=lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans hj (min_le_left _ _))
    have hj1 : j<(colorSet x true).card:=lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans hj (min_le_right _ _))
    have hprev : 0<Lambda n j x:=ih (le_trans (Nat.le_succ j) hj)
    have h0 : (0:ℝ)<(((colorSet x false).card-j:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt hj0
    have h1 : (0:ℝ)<(((colorSet x true).card-j:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt hj1
    have hp : (0:ℝ)<((j+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos j
    have hprod:=mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) h0) h1) hprev
    rw [←Lambda_recurrence n j x] at hprod
    exact (mul_pos_iff_of_pos_left hp).mp hprod

#print axioms Lambda_recurrence
#print axioms Lambda_pos
end AiMath.Quantum.Hamming
