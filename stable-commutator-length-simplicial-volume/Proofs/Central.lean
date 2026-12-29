module
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Function
variable {L B : Type*} [Group L] [Group B]

structure Central (L B : Type*) [Group L] [Group B] where
  π : L →* B
  onto : Surjective π
  central : π.ker ≤ Subgroup.center L

namespace Central
variable (C : Central L B)

def diagonal : Subgroup (L × L) where
  carrier := {u | u.1 = u.2 ∧ C.π u.1 = 1}
  one_mem' := ⟨rfl,map_one _⟩
  mul_mem' := by
    rintro ⟨x,y⟩ ⟨z,w⟩ ⟨h,h'⟩ ⟨g,g'⟩
    exact ⟨congrArg₂ (· * ·) h g, (map_mul C.π x z).trans (by
      change C.π x = 1 at h'
      change C.π z = 1 at g'
      rw [h',g',one_mul])⟩
  inv_mem' := by
    rintro ⟨x,y⟩ ⟨h,h'⟩
    exact ⟨congrArg Inv.inv h, (map_inv C.π x).trans (by
      change C.π x = 1 at h'
      rw [h',inv_one])⟩

instance : C.diagonal.Normal := by
  apply Subgroup.normal_of_le_center
  rintro ⟨x,y⟩ ⟨h,hx⟩
  change x = y at h
  subst y
  have he := Subgroup.mem_center_iff.mp (C.central (show x ∈ C.π.ker from hx))
  exact Subgroup.mem_center_iff.mpr (fun z => Prod.ext (he _) (he _))

abbrev Vertex := (L × L) ⧸ C.diagonal

def pair : L × L →* C.Vertex := QuotientGroup.mk' C.diagonal

def left : C.Vertex →* B :=
  QuotientGroup.lift C.diagonal (C.π.comp (MonoidHom.fst _ _)) (fun _ hx => hx.2)

def right : C.Vertex →* B :=
  QuotientGroup.lift C.diagonal (C.π.comp (MonoidHom.snd _ _)) (by
    intro x h
    change C.π x.2 = 1
    rw [← h.1]; exact h.2)

@[simp] theorem left_mk (x : L × L) : C.left (C.pair x) = C.π x.1 := rfl
@[simp] theorem right_mk (x : L × L) : C.right (C.pair x) = C.π x.2 := rfl

def both : L →* C.Vertex :=
  C.pair.comp ((MonoidHom.id L).prod (MonoidHom.id L))

theorem both_ker : C.π.ker ≤ C.both.ker := by
  intro x h
  change C.pair (x,x) = 1
  exact (QuotientGroup.eq_one_iff (N := C.diagonal) (x,x)).mpr ⟨rfl,h⟩

def edge : B →* C.Vertex :=
  C.π.liftOfSurjective C.onto ⟨C.both,C.both_ker⟩

theorem edge_lift (x : L) : C.edge (C.π x) = C.pair (x,x) := by
  have h := (C.π.liftOfSurjective C.onto (G₃ := C.Vertex)).symm_apply_apply
    ⟨C.both,C.both_ker⟩
  exact DFunLike.congr_fun (congrArg Subtype.val h) x

@[simp] theorem left_edge (b : B) : C.left (C.edge b) = b := by
  obtain ⟨x,rfl⟩ := C.onto b
  rw [edge_lift,left_mk]

@[simp] theorem right_edge (b : B) : C.right (C.edge b) = b := by
  obtain ⟨x,rfl⟩ := C.onto b
  rw [edge_lift,right_mk]

theorem edge_injective : Injective C.edge := LeftInverse.injective C.left_edge

end Central
end DiagonalAmalgam
