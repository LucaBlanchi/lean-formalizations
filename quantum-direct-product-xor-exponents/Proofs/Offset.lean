module

public import Proofs.LayerWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Centering the distinguished query yields a vector at the next level. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {B : End (Label n h)} {i : Fin n}


theorem link_self (i : Fin n) (v : Vec (Label n h)) : link i i v = 0 := sub_self _

theorem Face.link_sum (hg : Face S j g) (hn : b+2*h=n) (hb : 0 < b) (i : Fin n) :
    ∑ l ∈ S, link i l g = (#S:ℝ) • flip (offset (ratio b j) i g) := by
  let d := fun l => offset (ratio b j) l g
  have hc : ∑ l ∈ S, d l = 0 := (hg.balanced hn).center hb (hg.count hn)
  have he (l) : link i l g = flip (d i) - flip (d l) := by
    unfold d offset link oracle
    simp [map_sub]
  rw [sum_congr rfl (fun l _ => he l),sum_sub_distrib,sum_const,←map_sum,hc,map_zero,sub_zero,
    ← Nat.cast_smul_eq_nsmul ℝ]

theorem Face.raise (hg : Face S (j+1) g) (hn : b+2*h=n) (hb : 0 < b) (hi : i ∈ S)
    (U : Submodule ℝ (Vec (Label n h))) (hu : ∀ T v,Face T j v → v ∈ U) :
    flip (offset (ratio b (j+1)) i g) ∈ U := by
  have hc : (#S:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i,hi⟩).ne'
  apply (U.smul_mem_iff hc).mp
  rw [←hg.link_sum hn hb i]
  refine U.sum_mem fun l hl => ?_
  by_cases he : i=l
  · rw [he,link_self];exact U.zero_mem
  exact hu _ _ (.more hg hi hl he)

theorem Face.raised (hg : Face S (j+1) g) (hn : b+2*h=n) (hb : 0 < b) (hi : i ∈ S)
    (hB : Acts b z B) :
    let d := offset (ratio b (j+1)) i g
    dot g d = 0 ∧ B d = (responseAt b z j)⁻¹ • d ∧ B (flip d) = responseAt b z j • flip d ∧
      d ∈ W b z ∧ flip d ∈ W b z := by
  intro d
  have H (U : Submodule ℝ (Vec (Label n h))) (hu : ∀ T v, Face T j v → v ∈ U) :
      flip d ∈ U := hg.raise hn hb hi U hu
  let E (c : ℝ) : Submodule ℝ (Vec (Label n h)) := LinearMap.ker (B - c • LinearMap.id)
  have e (x c) : x ∈ E c ↔ B x = c • x := by simp [E,sub_eq_zero]
  have hw : flip d ∈ (E (responseAt b z j)⁻¹).comap flip :=
    H _ fun _ _ h => (e _ _).mpr (h.high hB)
  have hv : flip d ∈ E (responseAt b z j) :=
    H _ fun _ _ h => (e _ _).mpr (h.lower hB)
  have hs : flip d ∈ (W b z).comap flip := H _ fun _ _ h => (h.inside b z).2
  rw [Submodule.mem_comap,twice] at hw hs
  refine ⟨?_,(e _ _).mp hw,(e _ _).mp hv,hs,H _ fun _ _ h => (h.inside b z).1⟩
  let U : Submodule ℝ (Vec (Label n h)) :=
    { carrier := {u | dot g (flip u) = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by simp only [Set.mem_ofPred_eq] at hx hy ⊢;rw [map_add,add_right,hx,hy,add_zero]
      smul_mem' := fun c x hx => by simp only [Set.mem_ofPred_eq] at hx ⊢;rw [map_smul,scale_right,hx,mul_zero] }
  have ho : dot g (flip (flip d)) = 0 := H U fun _ _ h => hg.cross h
  rwa [twice] at ho

theorem offset_norm {u : ℝ} (ho : dot g (offset u i g) = 0) :
    dot (offset u i g) (offset u i g) = (1-u^2)*dot g g := by
  have he : dot (op i g) (op i g) = dot g g := by
    unfold dot
    exact sum_congr rfl fun x _ => by
      simp only [op,diag_apply,mul_mul_mul_comm (tone i x) (g x),tone_sq,one_mul]
  have eq : op i g = offset u i g + u • g := (sub_add_cancel _ _).symm
  rw [eq,addition,add_right,add_right,dot_scale,scale_right,dot_comm _ g,ho,
    dot_scale,scale_right] at he
  linarith

end DirectProduct.Layers
