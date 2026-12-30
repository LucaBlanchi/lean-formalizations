module
public import Proofs.Volume.Naming
public import Proofs.TorusPower
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Digits Words Obstruction
variable {J : Type} [Group J]

lemma integral_mark (x y : J) :
    (Diagonal.signedAction J).alt 2 (real (cell x y - cell y x)) = mark x y := by
  rw [real_sub,map_sub,cell,cell,simplex,simplex,real_single,real_single,mark,averaged_eq,averaged_eq]
  rfl

lemma ceiling [Group.IsFinitelyPresented J] {L : ℕ} (v : K L →* J)
    (x : Exact (Bar.bd J 2)) (B : Bar.C J 2 →ₗ[ℝ] ℝ)
    (hB : ∀ w, B (Bar.bd J 2 w) = x.val w) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ i, |B (mark (v (pin L 0 i)) (v (pin L 1 i)))| ≤ g i := by
  obtain ⟨A,f,p,h⟩ := efficient (v.comp (proj L))
  have e (i : ℕ) : value A 2 (pairExpr f i) =
      cell (v (pin L 0 i)) (v (pin L 1 i)) - cell (v (pin L 1 i)) (v (pin L 0 i)) := pair_value h i
  have hc (i : ℕ) : lower J ℤ 1 (value A 2 (pairExpr f i)) = 0 := by
    rw [e,map_sub,cell_boundary,cell_boundary,((commutes L i).map v).eq]
    abel
  let alt := Diagonal.signedAction J
  let b := B.comp (alt.alt 2).toLinearMap
  have hb (w : Bar.C J 3) : |b (Bar.bd J 2 w)| ≤ ‖x.val.comp (alt.alt 3)‖ * ‖w‖ := by
    change |B (alt.alt 2 (Bar.bd J 2 w))| ≤ _
    rw [Bar.Averager.alt_bd,hB,← Real.norm_eq_abs]
    exact (x.val.comp (alt.alt 3)).le_opNorm w
  obtain ⟨g,pg,hg⟩ := budget A _ (pair_pr p) hc b _ hb
  refine ⟨g,pg,fun i => ?_⟩
  have t := hg i
  rw [e,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,integral_mark] at t
  exact t

lemma target_index {g : ℕ → ℕ} (h : Computable g) (k n : ℕ) :
    ∃ i d : ℕ, tag i = k ∧ d ∈ out i ∧ d = (n+1)*(g i + 1) := by
  have t : Computable (fun i => (n+1)*(g i + 1)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const _) (Primrec.nat_add.to_comp.comp h (Computable.const 1))
  obtain ⟨i,hi,he⟩ := reaches t k
  exact ⟨i,_,hi,he,rfl⟩

end ZeroSeminorm.Vol
