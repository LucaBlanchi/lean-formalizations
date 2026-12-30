module

public import Proofs.ScalarTests
public import Proofs.ScaleArithmetic

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B M : Type} [CommGroup A] [Group B] [AddCommGroup M]
  {α : B →* MulAut A} (U : Subgroup (Ext α))

abbrev forget := (down U).rangeRestrict

lemma fibre (x : (forget U).ker) : x.val.val.right = 1 :=
  congrArg Subtype.val (show forget U x = 1 from x.property)

def toLattice : (forget U).ker →* A where
  toFun x := x.val.val.left
  map_one' := rfl
  map_mul' x y := by
    change x.val.val.left * α x.val.val.right y.val.val.left = _
    rw [fibre,map_one]; rfl

lemma toLattice_inj : Function.Injective (toLattice U) := by
  intro x y he
  exact Subtype.ext (Subtype.ext (SemidirectProduct.ext he ((fibre U x).trans (fibre U y).symm)))

variable [U.FiniteIndex] {j : RankFour →* A} (h : Localized j)

include h in
lemma stable : Function.Surjective (fun a : (forget U).ker => a^q) := by
  intro a
  obtain ⟨b,hb⟩ := h.roots (toLattice U a)
  change b ^ q = a.val.val.left at hb
  let V := U.comap (inl (φ:=α))
  let p := QuotientGroup.mk' V
  have hs : Function.Surjective (fun c : A ⧸ V => c ^ q) := by
    intro x; obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨t,ht⟩ := h.roots y
    exact ⟨p t,(map_pow p _ _).symm.trans (congrArg p ht)⟩
  have he : p b = 1 := by
    apply (Finite.injective_iff_surjective).mpr hs
    change p b ^ q = (1 : A ⧸ V)^q
    rw [one_pow,← map_pow,hb]
    apply (QuotientGroup.eq_one_iff _).mpr
    change inl _ ∈ U
    rw [← fibre_identity (fibre U a)]
    exact a.val.property
  let x : U := ⟨inl b,show b ∈ V from (QuotientGroup.eq_one_iff _).mp he⟩
  refine ⟨⟨x,show forget U x = 1 from Subtype.ext rfl⟩,?_⟩
  apply toLattice_inj U
  rw [map_pow]; exact hb

omit [U.FiniteIndex] in
lemma conjugate (x : U) {m : ℕ} (hm : ∀ a, α x.val.right a = a^m) : Twice (forget U) x m := by
  intro a
  apply Subtype.ext
  change x.val * a.val.val = a.val.val^m * x.val
  rw [fibre_identity (fibre U a),← mul_inv_eq_iff_eq_mul,conjugate_inl,hm,map_pow]

end ProfiniteFibres.Ordinary
