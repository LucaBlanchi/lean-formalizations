module

public import Matrices.BlockUnipotent
public import Matrices.SeparationOrder
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

namespace Matrices
open Matrix Topology
open scoped Classical
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ) (R : Type*) [CommRing R]

abbrev UnipotentCoordinates := ∀ a : UpperPair r,
  Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R

def unipotentBlock (x : UnipotentCoordinates m R) : BlockMat m R := fun i j =>
  if h : i < j then x ⟨(i,j),h⟩
  else if e : i = j then e ▸ (1 : Matrix (Fin (m i)) (Fin (m i)) R) else 0

@[simp] theorem unipotentBlock_diag (x : UnipotentCoordinates m R) (i : Fin r) :
    unipotentBlock m R x i i = 1 := by simp [unipotentBlock]
 theorem unipotentBlock_lower (x : UnipotentCoordinates m R) (i j : Fin r) (h : j < i) :
    unipotentBlock m R x i j = 0 := by simp [unipotentBlock,h.not_gt,h.ne']
 theorem unipotentBlock_upper (x : UnipotentCoordinates m R) (i j : Fin r) (h : i < j) :
    unipotentBlock m R x i j = x ⟨(i,j),h⟩ := by simp [unipotentBlock,h]
 theorem unipotentBlock_det (x : UnipotentCoordinates m R) :
    (flattenBlock (unipotentBlock m R x)).det = 1 :=
  flattenBlock_unit_det (unipotentBlock_lower m R x) (unipotentBlock_diag m R x)

def unipotentFromCoordinates (x : UnipotentCoordinates m R) : blockUnipotent m R :=
  ⟨Matrix.GeneralLinearGroup.mk'' (flattenBlock (unipotentBlock m R x))
    (by rw [unipotentBlock_det];exact isUnit_one),
    ⟨unipotentBlock_lower m R x,unipotentBlock_diag m R x⟩⟩

def unipotentToCoordinates (g : blockUnipotent m R) : UnipotentCoordinates m R :=
  fun a => unpackBlock g.val.val a.val.1 a.val.2

 theorem unipotent_reconstruct (g : blockUnipotent m R) :
    unipotentBlock m R (unipotentToCoordinates m R g) = unpackBlock g.val.val := by
  funext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact unipotentBlock_upper m R _ _ _ hij
  · exact (unipotentBlock_diag m R _ _).trans (g.property.2 i).symm
  · exact (unipotentBlock_lower m R _ _ _ hij).trans (g.property.1 i j hij).symm

def unipotentCoordinatesEquiv : UnipotentCoordinates m R ≃ blockUnipotent m R where
  toFun := unipotentFromCoordinates m R
  invFun := unipotentToCoordinates m R
  left_inv x := by
    funext a
    exact unipotentBlock_upper m R x a.val.1 a.val.2 a.property
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    exact congrArg flattenBlock (unipotent_reconstruct m R g)

variable [TopologicalSpace R] [IsTopologicalRing R]

 theorem unipotentFromCoordinates_continuous : Continuous (unipotentFromCoordinates m R) := by
  have hv : Continuous (fun x : UnipotentCoordinates m R => flattenBlock (unipotentBlock m R x)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x => unipotentBlock m R x i.1 j.1 i.2 j.2)
    unfold unipotentBlock
    split_ifs
    · exact (continuous_apply_apply i.2 j.2).comp (continuous_apply _)
    · exact continuous_const
    · exact continuous_const
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  constructor
  · exact hv
  · have hi : (fun x : UnipotentCoordinates m R => (unipotentFromCoordinates m R x).val.inv) =
        fun x => (flattenBlock (unipotentBlock m R x)).adjugate := by
      funext x
      let g := (unipotentFromCoordinates m R x).val
      have ha : g.val * g.val.adjugate = 1 := by
        rw [Matrix.mul_adjugate,show g.val.det = 1 from unipotentBlock_det m R x]
        simp
      calc
        g.inv = g.inv * (g.val * g.val.adjugate) := by rw [ha,Matrix.mul_one]
        _ = g.val.adjugate := by rw [←Matrix.mul_assoc,g.inv_val,Matrix.one_mul]
    change Continuous (fun x : UnipotentCoordinates m R => (unipotentFromCoordinates m R x).val.inv)
    rw [hi]
    exact hv.matrix_adjugate

omit [IsTopologicalRing R] in
 theorem unipotentToCoordinates_continuous : Continuous (unipotentToCoordinates m R) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h : Continuous (fun g : blockUnipotent m R => (g.val.val : Matrix (BlockIndex m) (BlockIndex m) R)) :=
    (Units.continuous_val (M:=Matrix (BlockIndex m) (BlockIndex m) R)).comp continuous_subtype_val
  exact (continuous_apply_apply (⟨a.val.1,i⟩ : BlockIndex m) (⟨a.val.2,j⟩ : BlockIndex m)).comp h

def unipotentCoordinatesHomeomorph : UnipotentCoordinates m R ≃ₜ blockUnipotent m R where
  __ := unipotentCoordinatesEquiv m R
  continuous_toFun := unipotentFromCoordinates_continuous m R
  continuous_invFun := unipotentToCoordinates_continuous m R

end
end Matrices
