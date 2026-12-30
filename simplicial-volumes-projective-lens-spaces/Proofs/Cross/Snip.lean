module

public import Proofs.Cross.CutFaces

/-! Capping with the first orientation and projecting to the second factor. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

namespace Orientation

variable {z : Sc A X (m+1)} (o : Orientation z)

def snip (n : ℕ) : Sc A (X × Y) (m+n+1) →ₗ[A] Sc A Y (n+1) :=
  applyCell fun x => o.eval (cell (takeFace m n x)) • cell (dropFace m n x)

lemma snip_cell (x : Sing (X × Y) (m+n+1)) :
    o.snip n (cell x) = o.eval (cell (takeFace m n x)) • cell (dropFace m n x) :=
  applyCell_cell _ _

lemma last_take (x : Sing (X × Y) (m+n+2)) :
    face (Fin.last (m+1)) ((footX X Y).comp (x.comp
      (reindex (fun j : Fin (m+2) => ⟨j.val,by omega⟩)))) = takeFace m (n+1) x := by
  have t : (fun j : Fin (m+2) => (⟨j.val,by omega⟩ : Fin (m+n+2))) ∘
      (Fin.last (m+1)).succAbove = initialD m (n+1) := by
    funext j
    simp [initialD]
  apply ContinuousMap.ext
  intro u
  simp only [face,takeFace,ContinuousMap.comp_apply,restrict_eq,t]

lemma snip_left (x : Sing (X × Y) (m+n+2)) :
    ∑ i : Fin (m+1), (-1:A)^(leftD m n i).val • o.snip n (cell (face (leftD m n i) x)) =
      (-1:A)^m • o.eval (cell (takeFace m (n+1) x)) • cell (face 0 (dropFace m (n+1) x)) := by
  have t := o.zero (cell ((footX X Y).comp (x.comp
    (reindex (fun j : Fin (m+2) => ⟨j.val,by omega⟩)))))
  rw [bd_cell,map_sum,Fin.sum_univ_castSucc,Fin.val_last,map_smul,last_take,
    pow_succ,mul_neg_one,neg_smul,add_neg_eq_zero] at t
  simp only [snip_cell,drop_left,take_left,smul_smul]
  rw [←sum_smul]
  simp only [map_smul,Fin.val_castSucc,smul_eq_mul] at t
  exact congrArg (· • _) t

lemma snip_right (x : Sing (X × Y) (m+n+2)) (j : Fin (n+1)) :
    (-1:A)^(rightD m n j).val • o.snip n (cell (face (rightD m n j) x)) =
      (-1:A)^m • o.eval (cell (takeFace m (n+1) x)) •
        (-1:A)^j.succ.val • cell (face j.succ (dropFace m (n+1) x)) := by
  rw [snip_cell,take_right,drop_right,show (rightD m n j).val = m+j.succ.val by
    simp [rightD];omega,pow_add]
  simp only [smul_smul,mul_comm,mul_assoc]

lemma snip_bd (w : Sc A (X × Y) (m+n+2)) : o.snip n (bd w) =
    (-1:A)^m • bd (o.snip (n+1) w) := by
  have q : (o.snip n).comp bd = (-1:A)^m • bd.comp (o.snip (Y:=Y) (n+1)) := by
    refine cell_ext fun x => ?_
    rw [LinearMap.comp_apply,bd_cell,map_sum,sum_splitD]
    simp only [map_smul,o.snip_left,o.snip_right]
    rw [LinearMap.smul_apply,LinearMap.comp_apply,o.snip_cell,map_smul,bd_cell]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_smul,smul_add,smul_sum]
  exact LinearMap.congr_fun q w

end Orientation

end CyclicBar.Geo
