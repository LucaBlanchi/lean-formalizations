module

public import Proofs.FiniteShift

@[expose] public section

namespace DenseSpectrum

open Set FreeGroup

variable {G X N H : Type} [Group G]

theorem finite_test [Group.ResiduallyFinite G] {g : G} (h : g ≠ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : G →* H), p g ≠ 1 := by
  obtain ⟨K,hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g h
  exact ⟨G ⧸ K.toSubgroup,inferInstance,inferInstance,QuotientGroup.mk' K.toSubgroup,
    fun he => hK ((QuotientGroup.eq_one_iff _).mp he)⟩

theorem finite_right [Group N] [Group.ResiduallyFinite G] {ρ : G →* MulAut N}
    (g : N ⋊[ρ] G) (hg : g.right ≠ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : N ⋊[ρ] G →* H), p g ≠ 1 := by
  obtain ⟨H,hg,hf,p,hp⟩ := finite_test hg
  exact ⟨H,hg,hf,p.comp SemidirectProduct.rightHom,hp⟩

variable [MulAction G X]

theorem extend_orbit {s : Set X} (hs : s.Finite) (h : Separates G X)
    [One H] (b : X → H) :
    ∃ (L : Type) (_ : Group L) (_ : Finite L) (p : G →* L) (q : X → H),
      (∀ g, p g = 1 → ∀ x, q (g • x) = q x) ∧ (∀ x ∈ s, q x = b x) ∧
      ∀ z, (∀ x ∈ s, ∀ g, p g = 1 → g • x ≠ z) → q z = 1 := by
  classical
  obtain ⟨L,lg,lf,p,hp⟩ := local_model h hs
  let R := MulAction.orbitRel p.ker X
  let f : s → Quotient R := fun x => ⟦x.val⟧
  have hi : Function.Injective f := by
    intro x y he
    have hh : R x.val y.val := Quotient.exact he
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hh)
    exact Subtype.ext (hp _ y.property _ x.property g.val g.property hg).symm
  let d : Quotient R → H := Function.extend f (fun x => b x.val) (fun _ => 1)
  refine ⟨L,lg,lf,p,fun x => d ⟦x⟧,?_,?_,?_⟩
  · intro g hg x
    apply congrArg d
    apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨g,hg⟩,rfl⟩)
  · intro x hx
    exact hi.extend_apply _ _ ⟨x,hx⟩
  · intro z hz
    have hn : ¬∃ x, f x = ⟦z⟧ := by
      rintro ⟨x,hx⟩
      have hh : R z x.val := Quotient.exact hx.symm
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hh)
      exact hz _ x.property g.val g.property hg
    simp [d,hn]

theorem shift_residual [Group.ResiduallyFinite G] (h : Separates G X) :
    Group.ResiduallyFinite (Shift G X) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0,0} ?_
  intro g hg
  by_cases hr : g.right = 1
  · have hl : g.left ≠ 1 := fun e => hg (SemidirectProduct.ext e hr)
    obtain ⟨U,T,hU,hT,hx,_,hw⟩ := patch g.left (1:FreeGroup X)
    obtain ⟨b,hb⟩ := local_perms (α := X) hU
    have := hU.to_subtype
    obtain ⟨L,lg,lf,p,q,hq,he,_⟩ := extend_orbit hT h b
    have hm : Matches U T q := by
      intro i hi
      rw [he i hi]
      exact hb T i hi
    obtain ⟨K,kg,kf,φ,hφ⟩ := finite_shift p q hq
    refine ⟨K,kg,kf,φ,fun e => hl ?_⟩
    have hv := hφ g 1 (e.trans (_root_.map_one φ).symm)
    have hh := hw U (Subset.refl _) q hm hx
    change lift q g.left = lift q 1 at hv
    rw [hv,_root_.map_one,smul_eq_mul,mul_one] at hh
    exact hh.symm
  · exact finite_right _ hr

end DenseSpectrum
