module

public import Proofs.Coset

@[expose] public section

namespace DenseSpectrum

open SemidirectProduct

abbrev Ambient := Shift Base X

noncomputable section

def first : Base →* Ambient := inr

def lastCopy : Base →* Ambient where
  toFun g := ⟨pair origin (g • origin), g⟩
  map_one' := SemidirectProduct.ext (by
    change pair origin ((1:Base) • origin) = 1
    simp [pair]) rfl
  map_mul' g h := SemidirectProduct.ext (by
    change pair origin ((g*h) • origin) = pair origin (g • origin) * act g (pair origin (h • origin))
    rw [act_pair,mul_smul]
    simp [pair,mul_assoc]) rfl

def D : Subgroup Ambient := first.range ⊔ lastCopy.range

def i₀ : Base →* D := first.codRestrict D fun g =>
  (show first.range ≤ D from le_sup_left) ⟨g,rfl⟩

def i₁ : Base →* D := lastCopy.codRestrict D fun g =>
  (show lastCopy.range ≤ D from le_sup_right) ⟨g,rfl⟩

theorem agree (a : Base) (ha : a ∈ edge) : i₀ a = i₁ a := by
  apply Subtype.ext
  refine SemidirectProduct.ext ?_ rfl
  change 1 = pair origin (a • origin)
  simp [fixed_origin ha,pair]

theorem fg_double : Group.FG D := by
  let : Group.FG Base := fg_base
  have hh (f : Base →* Ambient) : f.range.FG :=
    (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective f.rangeRestrict_surjective)
  exact (Group.fg_iff_subgroup_fg _).mpr ((hh first).sup (hh lastCopy))

open Classical in
noncomputable def alternating : Subgroup (FreeGroup X) :=
  allowed (fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial)

open scoped Classical in
theorem permutes (g : Base) {w : FreeGroup X} (hw : w ∈ alternating) :
    act g w ∈ alternating := by
  change Pairs (fun _ _ => True) (act g w).toWord
  rw [act_word]
  have h := (show Pairs (fun _ _ => True) w.toWord from hw)
  generalize w.toWord = l at *
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons trivial ih

def admissible : Subgroup Ambient where
  carrier := {u | u.left ∈ alternating}
  one_mem' := alternating.one_mem
  mul_mem' {x _} hx hy := alternating.mul_mem hx (permutes x.right hy)
  inv_mem' {x} hx := permutes x.right⁻¹ (alternating.inv_mem hx)

open scoped Classical in
theorem alternating_mem (u : D) : Pairs (fun _ _ => True) u.val.left.toWord := by
  have hi : D ≤ admissible := by
    refine sup_le ?_ ?_
    · rintro _ ⟨g,rfl⟩
      exact alternating.one_mem
    · rintro _ ⟨g,rfl⟩
      exact pair_mem (R := fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial) trivial
  exact hi u.property

end
end DenseSpectrum
