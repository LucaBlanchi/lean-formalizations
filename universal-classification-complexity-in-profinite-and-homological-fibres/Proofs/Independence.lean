module

public import Proofs.FreeBase

@[expose] public noncomputable section

namespace ProfiniteFibres.FreeBase
open Classical

def Independent (H : Type) [Group H] :=
  ∀ (U : Subgroup H) [U.FiniteIndex] (x y : H),
    (∀ g ∈ U, x * (g*y*g⁻¹) = (g*y*g⁻¹) * x) → x = 1 ∨ y = 1

open Monoid CoprodI
variable {B : Type} [Group B] [Infinite B]

lemma starts (K : Subgroup (Double B)) [K.FiniteIndex] (x : Double B) (hx : x ≠ 1)
    (k : Bool) : ∃ (g : Double B) (_ : g ∈ K) (j : Bool) (w : NeWord (Family B) k j),
      w.prod = joint B (g*x*g⁻¹) := by
  obtain ⟨i,j,v,hv⟩ := nonempty_word (show joint B x ≠ 1 from
    fun e => hx (joint_injective _ (e.trans (map_one _).symm)))
  by_cases h : k = i
  · subst k
    exact ⟨1,K.one_mem,j,v,by simpa using hv⟩
  obtain ⟨a,ha,ha',ha'',_⟩ := witness (K.comap (singleCopy k)) v.last
  obtain ⟨u,hu⟩ := suffix v k a⁻¹ (by simpa) (by rwa [inv_inv])
  exact ⟨singleCopy k a,ha,k,(NeWord.singleton (M:=Family B) (i:=k) a ha').append h u,
    by simp only [NeWord.append_prod,NeWord.prod_singleton,hu,hv,map_inv,map_mul,joint_copy,mul_assoc]⟩

lemma fresh (K : Subgroup B) [K.FiniteIndex] (y z : B) :
    ∃ x ∈ K, x ≠ 1 ∧ x ≠ y ∧ x⁻¹ ≠ z := by
  have hi : Set.Infinite (K : Set B) := by
    intro hf
    have := (K.finite_iff_finite_and_finiteIndex).mpr ⟨hf,inferInstance⟩
    exact not_finite B
  obtain ⟨x,hx,he⟩ := hi.exists_notMem_finite (show ({1,y,z⁻¹} : Set B).Finite by simp)
  simp at he
  exact ⟨x,hx,he.1,he.2.1,fun e => he.2.2 (by rw [← e,inv_inv])⟩

theorem independent_double : Independent (Double B) := by
  intro K _ x y h
  by_cases hx : x = 1
  · exact .inl hx
  right; by_contra hy
  obtain ⟨i,j,w,hw⟩ := nonempty_word (show joint B x ≠ 1 from
    fun e => hx (joint_injective _ (e.trans (map_one _).symm)))
  obtain ⟨g,hg,l,z,hz⟩ := starts K y hy i
  let k := !i
  have hk : k ≠ i := by cases i <;> decide
  obtain ⟨a,ha,ha',h₁,h₂⟩ := fresh (K.comap (singleCopy k)) z.last w.last
  obtain ⟨u,hu⟩ := suffix w k a ha' h₂
  obtain ⟨v,hv⟩ := suffix z k a⁻¹ (by simpa) (by rwa [inv_inv])
  have e := congrArg (joint B) (h (singleCopy k a*g) (K.mul_mem ha hg))
  rw [mul_inv_rev, mul_assoc (singleCopy k a), ← mul_assoc _ g y,
      show singleCopy k a * g * y * (g⁻¹ * (singleCopy k a)⁻¹) =
        singleCopy k a * (g*y*g⁻¹) * (singleCopy k a)⁻¹ by simp [mul_assoc]] at e
  simp only [map_mul,map_inv,joint_copy,← hw,mul_assoc] at e
  apply hk.symm
  apply first_letter (u.append hk v)
    ((NeWord.singleton (M:=Family B) (i:=k) a ha').append hk (v.append hk w))
  simpa only [NeWord.append_prod,NeWord.prod_singleton,hu,hv,hz,map_inv,map_mul,mul_assoc] using e

lemma independent_of_equiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (h : Independent H) : Independent G := by
  intro U _ x y hh
  have := Subgroup.FiniteIndex.map_of_surjective U (show Function.Surjective e.toMonoidHom from e.surjective)
  have he : e x = 1 ∨ e y = 1 := by
    apply h (U.map e.toMonoidHom) _ _
    rintro _ ⟨z,hz,rfl⟩
    simpa using congrArg e (hh z hz)
  simpa using he

end ProfiniteFibres.FreeBase
