module

public import Proofs.Definitions

@[expose] public section

namespace ZeroSeminorm

noncomputable section

universe u v w y z l
variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {C' : Type w} [NormedAddCommGroup C'] [NormedSpace ℝ C']
  {T' : Type y} [NormedAddCommGroup T'] [NormedSpace ℝ T']

def restrictEHL (b : T →L[ℝ] C) (b' : T' →L[ℝ] C')
    (i : C →L[ℝ] C') (j : T →L[ℝ] T') (h : ∀ t, i (b t) = b' (j t)) :
    EH b' →L[ℝ] EH b :=
  let R := (((ContinuousLinearMap.compL ℝ T T' ℝ).flip j).comp
    (Exact b').subtypeL).codRestrict (Exact b) (fun x => (restrictExact b b' i j h x).property)
  (Boundaries b').liftQL ((Boundaries b).mkQL.comp R) (by
    intro u hu
    obtain ⟨f,hf⟩ := hu
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨f.comp i,fun t => by rw [ContinuousLinearMap.comp_apply,h,hf]; rfl⟩)

theorem restrict_injective (b : T →L[ℝ] C) (b' : T' →L[ℝ] C')
    (i : C →L[ℝ] C') (j : T →L[ℝ] T') (h : ∀ t, i (b t) = b' (j t))
    (p : C' →L[ℝ] C) (q : T' →L[ℝ] T) (hq : ∀ t, b (q t) = p (b' t))
    (H : C' →L[ℝ] T') (hH : ∀ t, b' (t - j (q t) - H (b' t)) = 0) :
    Function.Injective (restrictEHL b b' i j h) := by
  intro u v huv
  obtain ⟨x,rfl⟩ := (Boundaries b').mkQ_surjective u
  obtain ⟨y,rfl⟩ := (Boundaries b').mkQ_surjective v
  let R := restrictExact b b' i j h
  change (Boundaries b).mkQ (R x) = (Boundaries b).mkQ (R y) at huv
  have hx := (Submodule.Quotient.eq _).mp huv
  obtain ⟨f,hf⟩ := hx
  let z := x-y
  have hh (t) : f (b t) = z.val (j t) := hf t
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨f.comp p + z.val.comp H,?_⟩
  intro t
  change f (p (b' t)) + z.val (H (b' t)) = z.val t
  rw [← hq,hh]
  obtain ⟨g,hg⟩ := z.property
  have he := hg (t - j (q t) - H (b' t))
  rw [hH,map_zero,map_sub,map_sub] at he
  linarith

end
end ZeroSeminorm
