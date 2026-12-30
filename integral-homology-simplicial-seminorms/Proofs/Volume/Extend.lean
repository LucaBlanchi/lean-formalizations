module
public import Proofs.Volume.Straighten

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open SemidirectProduct Multiplicative
variable {G : Type} [Group G]

lemma extend (t x y : G) (hx : t*x = x*y*x*t) (hy : t*y = y*x*t) :
    ∃ r : E →* G, r meridian = t ∧ r (u a) = x ∧ r (u b) = y := by
  let l := FreeGroup.lift fun j : Bool => if j then y else x
  have la : l a = x := FreeGroup.lift_apply_of
  have lb : l b = y := FreeGroup.lift_apply_of
  have h : l.comp φ.toMonoidHom = (MulAut.conj t).toMonoidHom.comp l := by
    refine FreeGroup.ext_hom _ _ ?_
    intro j
    cases j
    · change l (φ a) = t*l a*t⁻¹
      rw [φa,fa,map_mul,map_mul,la,lb,hx,mul_inv_cancel_right]
    change l (φ b) = t*l b*t⁻¹
    rw [φb,fb,map_mul,lb,la,hy,mul_inv_cancel_right]
  let g := zpowersHom _ t
  have gt : g (ofAdd 1) = t := zpow_one _
  have hh (i : Multiplicative ℤ) :
      l.comp (act i).toMonoidHom = (MulAut.conj (g i)).toMonoidHom.comp l := by
    suffices e : ∀ i, ∀ z, l (act i z) = MulAut.conj (g i) (l z) from MonoidHom.ext (e i)
    refine along _ (by simp) ?_
    intro j
    have hc (z : F) : l (φ z) = MulAut.conj t (l z) := DFunLike.congr_fun h z
    simp only [map_mul,act_one,MulAut.mul_apply,gt,hc,(MulAut.conj t).injective.eq_iff]
  exact ⟨SemidirectProduct.lift l g hh,by simp [meridian,gt],by simp [u,la],by simp [u,lb]⟩

lemma uniq {s r : E →* G} (ht : s meridian = r meridian)
    (ha : s (u a) = r (u a)) (hb : s (u b) = r (u b)) : s = r := by
  apply SemidirectProduct.hom_ext
  · exact FreeGroup.ext_hom _ _ (by rintro (_|_); exact ha;exact hb)
  refine MonoidHom.ext ?_
  intro i
  have e : (inr i : E) = meridian ^ i.toAdd := by
    simp [meridian,← map_zpow,← ofAdd_zsmul]
  simp [e,ht]

end ZeroSeminorm.Vol
