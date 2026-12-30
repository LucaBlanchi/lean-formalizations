module

public import Proofs.Pencils
public import Proofs.Rigid

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

namespace Pencil
open SemidirectProduct
variable (A : Pencil p K D)

lemma faithful_action (ha : Full p a) (d : D) (h : ∀ x, (A.action a).ρ d x = x) : d = 1 := by
  obtain ⟨x,hx⟩ := A.onto 1
  have he : x + A.soc (A.lin a d * A.top x) = x := h (Multiplicative.ofAdd x)
  rw [hx,mul_one,add_eq_left,← A.soc.map_zero] at he
  exact A.faithful _ ha d (A.inj he)

lemma range_ker (t : P →* D) : Nat.card P = Nat.card t.range * Nat.card t.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup t.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange t).toEquiv]

lemma kernel_bound [Finite P] (ha : Full p a)
    (t : P →* D) (ht : Function.Surjective t)
    (f : ((A.action a).restrict t).Split →* T) (hi : Function.Injective (f.comp inl)) :
    Nat.card A.V * Nat.card D ∣ Nat.card T := by
  let M := (A.action a).restrict t
  have kill (g : f.ker) : g.val.right ∈ t.ker := by
    apply A.faithful_action ha
    intro x
    apply hi
    change f (inl (M.ρ g.val.right x)) = f (inl x)
    erw [← Act.conjugate g.val x,map_mul,map_mul,map_inv,show f g.val = 1 from g.property,
      one_mul,inv_one,mul_one]
  let q : f.ker →* t.ker :=
    (rightHom.comp f.ker.subtype).codRestrict t.ker kill
  have inj : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    have e : g.val.right = 1 := congrArg Subtype.val (show q g = 1 from hg)
    have h : g.val = inl g.val.left := SemidirectProduct.ext rfl e
    have hz : (f.comp inl) g.val.left = 1 := by
      change f _ = 1
      rw [← h]
      exact g.property
    rw [Subgroup.mem_bot]
    exact Subtype.ext (SemidirectProduct.ext (hi (hz.trans (map_one _).symm)) e)
  have he := range_ker f
  rw [SemidirectProduct.card] at he
  have he' : Nat.card P = Nat.card D * Nat.card t.ker := by
    rw [range_ker t,MonoidHom.range_eq_top.mpr ht,Subgroup.card_top]
  rw [he',← mul_assoc] at he
  have hdiv := Subgroup.card_dvd_of_injective q inj
  apply dvd_trans _ f.range.card_subgroup_dvd_card
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α := f.ker))
  change Nat.card M * Nat.card D * Nat.card f.ker ∣ _
  rw [← he]
  exact Nat.mul_dvd_mul_left _ hdiv

lemma no_injection [Finite P] (ha : Full p a)
    (t : P →* D) (ht : Function.Surjective t) (r : P →* T) (B : Ab T)
    (h : ¬Nat.card A.V * Nat.card D ∣ Nat.card T)
    (f : ((A.action a).restrict t).intertwine r B) : ¬Function.Injective f.val := by
  intro hi
  let M := (A.action a).restrict t
  apply h
  apply A.kernel_bound ha t ht (M.to_split r B f).val.val
  rw [M.to_split_inl]
  exact Subtype.val_injective.comp hi

end Pencil
end TwoProfiles.Families
