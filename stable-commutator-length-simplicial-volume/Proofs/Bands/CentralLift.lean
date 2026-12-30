module
public import Proofs.Bands.WordsLift

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {G H L B : Type} [Group G] [Group H] [Group L] [Group B] {ι : Type}
variable (u : FreeGroup ι →* FreeGroup ι) (R : Set (FreeGroup ι))

lemma hull_central {r : FreeGroup ι} (hr : r ∈ R) :
    π₀ u R r ∈ Subgroup.center (hull u R) := by
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨x,rfl⟩ := onto₀ u R z
  refine (commute_gen (FreeGroup.closure_range_of ι) (π₀ u R) (π₀ u R r) ?_ x).eq
  rintro _ ⟨i,rfl⟩
  have h := killed₀ u R (Or.inr ⟨(i,r),⟨Set.mem_univ _,hr⟩,rfl⟩)
  rwa [map_commutatorElement,commutatorElement_eq_one_iff_commute] at h

lemma to_base (p : FreeGroup ι →* G) (hp : Surjective p)
    (hu : ∀ x, p (u x) = p x) (hR : Subgroup.normalClosure R = p.ker) :
    Nonempty (Central (hull u R) G) := by
  have rel : Subgroup.normalClosure (impose u R) ≤ p.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (⟨i,rfl⟩|⟨⟨i,r⟩,⟨_,hr⟩,rfl⟩)
    · rw [SetLike.mem_coe,MonoidHom.mem_ker,map_mul,map_inv,hu,mul_inv_cancel]
    · have h : p r = 1 := show r ∈ p.ker from hR ▸ (Subgroup.subset_normalClosure hr)
      simp [MonoidHom.mem_ker,h,commutatorElement_def]
  let a := QuotientGroup.lift _ p rel
  refine ⟨a,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := hp x
    exact ⟨π₀ u R x,rfl⟩
  · intro x hx
    obtain ⟨x,rfl⟩ := onto₀ u R x
    have le : Subgroup.normalClosure R ≤ (Subgroup.center (hull u R)).comap (π₀ u R) :=
      Subgroup.normalClosure_le_normal (fun _ hr => hull_central u R hr)
    rw [hR] at le
    exact le (show x ∈ p.ker from hx)

lemma hull_lifts (hu : ∀ x, u x ∈ commutator (FreeGroup ι)) : Lifts (hull u R) := by
  intro L B _ _ C f
  obtain ⟨q,hq⟩ := lift_free C (f.comp (π₀ u R))
  have he (x) : C.π (q (u x)) = C.π (q x) := by
    rw [hq,hq,MonoidHom.comp_apply,← MonoidHom.comp_apply (π₀ u R),u_ident,MonoidHom.comp_apply]
  have rel : Subgroup.normalClosure (impose u R) ≤ (q.comp u).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (⟨i,rfl⟩|⟨⟨i,r⟩,⟨_,hr⟩,rfl⟩)
    · rw [SetLike.mem_coe,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
      exact (agree C (q.comp u) q he (hu (FreeGroup.of i))).symm
    rw [SetLike.mem_coe,MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    refine central_lift C q (q (u r)) ?_ (hu _)
    intro x
    rw [he,hq,hq,MonoidHom.comp_apply,MonoidHom.comp_apply]
    exact (show Commute (π₀ u R r) (π₀ u R x) from
      (Subgroup.mem_center_iff.mp (hull_central u R hr) _).symm).map f
  refine ⟨QuotientGroup.lift _ _ rel,MonoidHom.ext ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := onto₀ u R y
  exact (he x).trans (hq _)

end DiagonalAmalgam.Bands
