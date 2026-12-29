module

public import Proofs.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Logic.Equiv.Fintype

/-! Relabelling the coordinates and exchanging the two layers. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ}


def rename (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Label n h) where
  toFun x := (x.1, ⟨x.2.val.map σ.toEmbedding, by rw [card_map,x.2.property]⟩)
  invFun x := (x.1, ⟨x.2.val.map σ.symm.toEmbedding, by rw [card_map,x.2.property]⟩)
  left_inv := by
    intro x;refine Prod.ext rfl ?_;apply Subtype.ext;ext
    simp only [mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]
  right_inv := by
    intro x;refine Prod.ext rfl ?_;apply Subtype.ext;ext
    simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]

def negate : Equiv.Perm (Label n h) where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv := by intro x;simp
  right_inv := by intro x;simp

@[simp] theorem negate_target (x : Label n h) : target (negate x) = - target x := by
  cases h : x.1 <;> simp [target,negate,h]
@[simp] theorem negate_tone (i : Fin n) (x : Label n h) : tone i (negate x) = tone i x := rfl
@[simp] theorem rename_target (σ : Equiv.Perm (Fin n)) (x : Label n h) :
    target (rename σ x) = target x := rfl
@[simp] theorem rename_tone (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : Label n h) :
    tone i (rename σ x) = tone (σ.symm i) x := by
  simp only [tone,rename,Equiv.coe_fn_mk,mem_map_equiv]

theorem transitive (n h : ℕ) : symmetric (code (n:=n) (h:=h)) target := by
  intro x y
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq x.2.val y.2.val
    (x.2.property.trans y.2.property.symm)
  by_cases e : x.1=y.1
  · exact ⟨rename σ,⟨⟨1,by norm_num,by simp⟩,fun i =>
      ⟨σ.symm i,1,by norm_num,by simp⟩⟩,Prod.ext e (Subtype.ext hσ)⟩
  have he : (!x.1) = y.1 := by cases a : x.1 <;> cases b : y.1 <;> simp_all
  refine ⟨(rename σ).trans negate,⟨⟨-1,by norm_num,by simp⟩,fun i =>
      ⟨σ.symm i,-1,by norm_num,by simp⟩⟩,Prod.ext he (Subtype.ext hσ)⟩

end DirectProduct.Layers
