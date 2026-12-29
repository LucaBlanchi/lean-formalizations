module
public import Proofs.Area
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset
namespace Area
variable {V R : Type} [AddCommGroup V] [Fintype V] [CommRing R]

def axis (c : R) : W V R := ⟨0,0,0,c⟩
omit [Fintype V] in
@[simp] theorem axis_val (c : R) : (axis (V:=V) c).C = c := rfl
@[simp] theorem axis_zero : axis (V:=V) (0:R) = 1 := rfl

theorem central (g : W V R) (c : R) : Commute (axis c) g := by
  change times (axis c) g = times g (axis c)
  apply W.ext <;> simp [times,axis,cross,add_comm]

theorem axis_add (c d : R) : axis (V:=V) (c+d) = axis c * axis d := by
  change _ = times _ _
  apply W.ext <;> simp [times,axis,cross] <;> rfl

theorem axis_neg (c : R) : axis (V:=V) (-c) = (axis c)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← axis_add,neg_add_cancel,axis_zero]

theorem area_comm {g h : W V R} (hg : g.z = 0) (hh : h.z = 0) :
    ⁅g,h⁆ = axis (cross 0 g.A h.B - cross 0 h.A g.B) := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  change times _ _ = times (times _ _) _
  apply W.ext <;> simp [times,axis,hg,hh,add_comm,cross]
  ring

theorem conjugate {g h : W V R} (hg : g.z = 0) (t : V) :
    (h*g*h⁻¹).A t = g.A (t-h.z) ∧ (h*g*h⁻¹).B t = g.B (t-h.z) := by
  simp [hg,add_comm]

theorem first (f : P →* W V R) : ∀ w ∈ D₁, (f w).z = 0 := by
  let L : Subgroup (W V R) := {
    carrier := {g | g.z = 0}
    one_mem' := rfl
    mul_mem' := by intro a b ha hb; exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)
    inv_mem' := by intro a ha; exact (congrArg Neg.neg ha).trans neg_zero }
  suffices D₁ ≤ L.comap f from fun _ h => this h
  apply Subgroup.commutator_le.mpr
  intro g _ h _
  change (f ⁅g,h⁆).z = 0
  simp [commutatorElement_def]

theorem second (f : P →* W V R) (w : P) (hw : w ∈ D₂) :
    f w = axis (f w).C := by
  let L : Subgroup (W V R) := {
    carrier := {g | ∃ c, g = axis c}
    one_mem' := ⟨0,rfl⟩
    mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨_,(axis_add a b).symm⟩
    inv_mem' := by rintro _ ⟨a,rfl⟩;exact ⟨_,(axis_neg a).symm⟩ }
  have ho : D₂ ≤ L.comap f := by
    apply Subgroup.commutator_le.mpr
    intro g hg h hh
    exact ⟨_,(map_commutatorElement f g h).trans (area_comm (first f _ hg) (first f _ hh))⟩
  obtain ⟨c,hc⟩ : ∃ c, f w = axis c := ho hw
  rw [hc,axis_val]

end Area
end FiniteResidual
