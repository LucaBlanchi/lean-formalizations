module
public import Proofs.Paired.Copies

@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

open Finset Chain
variable {K : Family} {n : ℕ} {I : Type*} [Fintype I]

lemma list_induction (P : C K (n+1) → ℝ → Prop)
    (zero : P 0 0)
    (add : ∀ x y d r c, 0 < c → P x d → P y r → P (x + c • y) (d + c * r))
    (base : ∀ m x, glued K n m x → bd K n x = 0 → P x m)
    (a : I → K.obj (n+1)) (e w : I → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1)
    (hw : ∀ i, 0 ≤ w i) (h : bd K n (listChain (K := K) a e w) = 0) :
    P (listChain (K := K) a e w) (∑ i, w i) := by
  apply cone w hw (fun z => P (listChain (K := K) a e z) (∑ i, z i))
  · simpa [listChain] using zero
  · intro u v c hc hu hv
    simpa only [listChain,add_mul,mul_assoc,add_smul,mul_smul,sum_add_distrib,
      mul_sum,Finset.smul_sum] using add _ _ _ _ c hc hu hv
  · intro f m hm
    have H := integral_cycle a e w he h f
    simp only [hm] at H
    simpa only [Nat.cast_sum] using base _ _ (copies a e he m H) H

/-- Transfer to arbitrary real cycles with exact control of the cost.
Face pairings are over identical parametrized faces with opposite signs. -/
theorem induction_on_cycles (P : C K (n+1) → ℝ → Prop)
    (zero : P 0 0)
    (add : ∀ x y d r c, 0 < c → P x d → P y r → P (x + c • y) (d + c * r))
    (base : ∀ m x, glued K n m x → bd K n x = 0 → P x m)
    (x : C K (n+1)) (hx : bd K n x = 0) : P x ‖x‖ := by
  let S := Finsupp.support x
  let w (i : S) := ‖Finsupp.toFun x i‖
  let e (i : S) : ℝ := if 0 ≤ Finsupp.toFun x i then 1 else -1
  have he (i) : e i = 1 ∨ e i = -1 := by unfold e; split <;> simp
  have hw (i) : w i * e i = Finsupp.toFun x i := by
    unfold w e
    rw [Real.norm_eq_abs]
    split
    · simp [abs_of_nonneg ‹_›]
    · simp [abs_of_neg (not_le.mp ‹_›)]
  have heq : listChain (K := K) (fun i : S => i.val) e w = x := by
    simp only [listChain,hw]
    exact (S.sum_attach (fun i => Finsupp.toFun x i • basis i)).trans (expand x)
  have hn : (∑ i : S, w i) = ‖x‖ := by
    rw [norm_sum,← Finset.sum_attach S (fun i => ‖Finsupp.toFun x i‖)]
    rfl
  have hh := list_induction (K := K) (n := n) P zero add base (fun i : S => i.val)
    e w he (fun i => norm_nonneg _) (by rwa [heq])
  rwa [heq,hn] at hh

end ProductVolume.Singular.Paired
