module

public import Proofs.Class

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open Module
namespace Absolute

theorem sub_bot (R : Type v) [CommRing R] (X : SSet.{u}) (d : ℕ) :
    subchains R (⊥ : X.Subcomplex) d = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨_,h,_⟩
  exact False.elim h

theorem factor {B C : Type w} [AddCommGroup B] [AddCommGroup C]
    [Module K B] [Module K C] (f : B →ₗ[K] C) (g : B →ₗ[K] K)
    (h : f.ker ≤ g.ker) : ∃ t : C →ₗ[K] K, ∀ b, t (f b) = g b := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t,ht⟩ := (g.comp s).exists_extend
  refine ⟨t,fun b => ?_⟩
  have hc : f (s (f.rangeRestrict b)) = f b :=
    congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict b))
  have hz : s (f.rangeRestrict b) - b ∈ f.ker := by
    rw [LinearMap.mem_ker,map_sub,hc,sub_self]
  have hw := LinearMap.mem_ker.mp (h hz)
  rw [map_sub,sub_eq_zero] at hw
  exact (DFunLike.congr_fun ht (f.rangeRestrict b)).trans hw

theorem eval_closed (a : cocycles R X d) :
    relations R (⊥ : X.Subcomplex) d ≤ (Finsupp.linearCombination R a.val).ker := by
  rw [relations,sub_bot,bot_sup_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,boundary,map_sum]
  simp only [map_smul,Finsupp.linearCombination_single,one_smul]
  exact a.property x

def onHom (a : cocycles R X d) :
    homology R (⊥ : X.Subcomplex) d →ₗ[R] R :=
  ((relations R ⊥ d).liftQ (Finsupp.linearCombination R a.val) (eval_closed a)).comp
    (homology R ⊥ d).subtype

theorem onHom_eval (a : cocycles R X d) (c : Chains R X d)
    (α : homology R (⊥ : X.Subcomplex) d)
    (hc : (relations R ⊥ d).mkQ c = α.val) :
    onHom a α = Finsupp.linearCombination R a.val c := by
  unfold onHom
  rw [LinearMap.comp_apply,Submodule.subtype_apply, ← hc]
  rfl

def kronecker (R : Type v) [CommRing R] (X : SSet.{u}) (d : ℕ) :
    cocycles R X d →ₗ[R] (homology R (⊥ : X.Subcomplex) d →ₗ[R] R) where
  toFun := onHom
  map_add' a b := by
    ext x
    simp only [LinearMap.add_apply,onHom_eval _ _ x (represents ⊥ x).2,
      lc_eval, Submodule.coe_add,Pi.add_apply, smul_add,sum_add_distrib]
  map_smul' t a := by
    ext x
    simp only [RingHom.id_apply,LinearMap.smul_apply,onHom_eval _ _ x (represents ⊥ x).2,
      lc_eval, Submodule.coe_smul_of_tower,Pi.smul_apply, smul_comm _ t,smul_sum]

theorem surj (K : Type v) [Field K] (X : SSet.{u}) (d : ℕ) :
    Function.Surjective (kronecker K X d) := by
  intro l
  obtain ⟨g,hg⟩ := l.exists_extend
  let a := fun x : X _⦋d⦌ => g (classOf K ⊥ x)
  have hc : Closed K a := by
    intro x
    simpa only [a,map_sum,map_smul,map_zero] using congrArg g (classOf_closed K ⊥ d x)
  refine ⟨⟨a,hc⟩,?_⟩
  rw [← hg]
  ext α
  obtain ⟨c,_,he⟩ := Submodule.mem_map.mp α.property
  change onHom ⟨a,hc⟩ α = g α.val
  rw [onHom_eval _ c α he,← he]
  change Finsupp.linearCombination K a c = _
  have hl : Finsupp.linearCombination K a = g.comp (relations K ⊥ d).mkQ := by
    apply Finsupp.lhom_ext'
    intro x
    ext
    simp [a,classOf]
  rw [hl]
  rfl

end Absolute

end
end CapVolume
