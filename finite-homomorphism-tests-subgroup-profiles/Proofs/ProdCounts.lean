module

public import Proofs.Cancel
public import Proofs.Shapiro

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical Finset
variable {Q T G : Type} [Group Q] [Group T] [Group G]

variable (A B : Act Q)

lemma left_prod (r : T →* Q) : (product A B).left r = A.left r * B.left r := by
  rw [left,left,left,← Nat.card_prod]
  exact Nat.card_congr {
    toFun f := (⟨fun t => (f.val t).1,fun x y => congrArg Prod.fst (f.2 x y)⟩,
      ⟨fun t => (f.val t).2,fun x y => congrArg Prod.snd (f.2 x y)⟩)
    invFun z := ⟨fun t => (z.1.val t,z.2.val t),fun x y => Prod.ext (z.1.2 x y) (z.2.2 x y)⟩
    left_inv _ := rfl
    right_inv _ := rfl }

lemma inl_resp : A.Respects (product A B) (MonoidHom.inl A B) := by
  intro q x
  exact Prod.ext rfl (map_one (B.ρ q)).symm

lemma inr_resp : B.Respects (product A B) (MonoidHom.inr A B) := by
  intro q x
  exact Prod.ext (map_one (A.ρ q)).symm rfl

lemma right_prod (r : Q →* T) (C : Ab T) :
    (product A B).right r C = A.right r C * B.right r C := by
  rw [right,right,right,← Nat.card_prod]
  apply Nat.card_congr
  refine {
    toFun f := (pull r C _ (inl_resp A B) f,pull r C _ (inr_resp A B) f)
    invFun z := ⟨z.1.val.coprod z.2.val,fun q x => ?_⟩
    left_inv f := ?_
    right_inv z := ?_ }
  · change (z.1.val (A.ρ q x.1)).val * (z.2.val (B.ρ q x.2)).val =
      MulAut.conj (r q) ((z.1.val x.1).val * (z.2.val x.2).val)
    rw [z.1.2,z.2.2,map_mul]
  · apply Subtype.ext
    apply MonoidHom.ext
    intro x
    change f.val (x.1,1) * f.val (1,x.2) = f.val x
    erw [← map_mul f.val]
    exact congrArg f.val (Prod.ext (mul_one _) (one_mul _))
  · apply Prod.ext
    · exact Subtype.ext (MonoidHom.ext fun x => show z.1.val x * z.2.val 1 = _ by
        rw [map_one,mul_one])
    · exact Subtype.ext (MonoidHom.ext fun x => show z.1.val 1 * z.2.val x = _ by
        rw [map_one,one_mul])

variable [Finite Q]

lemma rigid_prod (h : Nat.card Q < Nat.card B) : (product A B.regular).Rigid :=
  (rigid_regular h).lift (MonoidHom.inr A B.regular) (MonoidHom.snd _ _)
    (fun _ _ => rfl) (fun _ => rfl)

lemma regular_twist (π : MulAut Q) :
    B.regular.Equivalent (B.regular.restrict π.toMonoidHom) := by
  let e : B.regular ≃* B.regular := {
    toFun x q := x (π.symm q)
    invFun x q := x (π q)
    left_inv _ := funext fun _ => by simp
    right_inv _ := funext fun _ => by simp
    map_mul' _ _ := rfl }
  refine ⟨e,fun q x => funext fun t => ?_⟩
  change x (π.symm t * q) = x (π.symm (t * π q))
  rw [map_mul,π.symm_apply_apply]

lemma split_twist (C : Act Q) (h : Nat.card Q < Nat.card C)
    (e : (product A C.regular).Split ≃* (product B C.regular).Split) :
    ∃ π : MulAut Q, A.Equivalent (B.restrict π.toMonoidHom) := by
  obtain ⟨π,r,hπ,hr⟩ := (rigid_prod B C h).action_iso e
  let d := MulEquiv.ofBijective π ⟨Finite.injective_iff_surjective.mpr hπ,hπ⟩
  exact ⟨d,cancel (C := C.regular) (E := C.regular.restrict d.toMonoidHom) ⟨r,hr⟩ (regular_twist C d)⟩

end TwoProfiles.Tests.Act
