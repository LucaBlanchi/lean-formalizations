module
public import Proofs.Bands.CentralLift

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {G H : Type} [Group G] [Group H]

variable {K : Type} [Group K]

def twist (u : H → K) : H →* Equiv.Perm (H × K) where
  toFun g :=
    { toFun := fun (x,n) => (g*x,u (g*x) * (u x)⁻¹ * n)
      invFun := fun (x,n) => (g⁻¹*x,u (g⁻¹*x) * (u x)⁻¹ * n)
      left_inv := by rintro ⟨x,n⟩; simp [mul_assoc]
      right_inv := by rintro ⟨x,n⟩; simp [mul_assoc] }
  map_one' := by ext ⟨x,n⟩ <;> simp
  map_mul' := by
    intro x y
    apply Equiv.ext
    rintro ⟨z,n⟩
    change (x*y*z,u (x*y*z) * (u z)⁻¹ * n) =
      (x*(y*z),u (x*(y*z)) * (u (y*z))⁻¹ * (u (y*z) * (u z)⁻¹ * n))
    simp [mul_assoc]

lemma double_ind {motive : DoubleFree G → Prop}
    (l : ∀ x, motive (in₁ x)) (r : ∀ x, motive (in₂ x))
    (mul : ∀ x y, motive x → motive y → motive (x*y)) (inv : ∀ x, motive x → motive x⁻¹) :
    ∀ x, motive x := by
  let S : Subgroup (DoubleFree G) :=
    { carrier := {x | motive x}
      one_mem' := by simpa using l 1
      mul_mem' := fun {x y} => mul x y
      inv_mem' := fun {x} => inv x }
  obtain ⟨f,hl,hr⟩ := universal unitMap unitMap (in₁.codRestrict S l) (in₂.codRestrict S r)
    (MonoidHom.ext (fun x => Subtype.ext (by simp [unitMap])))
  have e : S.subtype.comp f = MonoidHom.id _ := by
    apply PushoutI.hom_ext_nonempty
    rintro (_|_)
    · exact congrArg (fun u : G →* S => S.subtype.comp u) hl
    · exact congrArg (fun u : G →* S => S.subtype.comp u) hr
  intro x
  have hx : motive ((S.subtype.comp f) x) := (f x).property
  rwa [e] at hx

lemma double_fg [Group.FG G] : Group.FG (DoubleFree G) := by
  obtain ⟨s,h,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let t := (in₁ '' s ∪ in₂ '' s : Set (DoubleFree G))
  refine Group.fg_iff.mpr ⟨t,?_,(hs.image _).union (hs.image _)⟩
  let S := Subgroup.closure t
  have le (f : G →* DoubleFree G) (hf : f '' s ⊆ t) : ∀ x, f x ∈ S := by
    have e : Subgroup.closure s ≤ S.comap f := (Subgroup.closure_le _).mpr
      (fun x hx => Subgroup.subset_closure (hf ⟨x,hx,rfl⟩))
    rw [h] at e
    exact fun x => e (Subgroup.mem_top x)
  exact top_unique fun x _ => double_ind (motive:=fun x => x ∈ S)
    (le in₁ Set.subset_union_left) (le in₂ Set.subset_union_right)
    (fun _ _ => S.mul_mem) (fun _ => S.inv_mem) x

end DiagonalAmalgam.Bands
