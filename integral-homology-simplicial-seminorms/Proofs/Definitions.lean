module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Quotient

@[expose] public section

namespace ZeroSeminorm

noncomputable section

universe u v w y z l
variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {C' : Type w} [NormedAddCommGroup C'] [NormedSpace ℝ C']
  {T' : Type y} [NormedAddCommGroup T'] [NormedSpace ℝ T']

/-- The submodule of bounded cochains admitting an ordinary primitive. -/
def Exact (b : T →L[ℝ] C) : Submodule ℝ (T →L[ℝ] ℝ) where
  carrier := {u | ∃ f : C →ₗ[ℝ] ℝ, ∀ t, f (b t) = u t}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,fun t => congrArg₂ (· + ·) (hf t) (hg t)⟩
  smul_mem' := by
    rintro r u ⟨f,hf⟩
    exact ⟨r • f,fun t => congrArg (r • ·) (hf t)⟩

/-- Bounded cochains admitting a bounded primitive. No closure is taken. -/
def Boundaries (b : T →L[ℝ] C) : @Submodule ℝ (Exact b) Real.semiring
    (inferInstance : SeminormedAddCommGroup (Exact b)).toAddCommGroup.toAddCommMonoid
    (inferInstance : NormedSpace ℝ (Exact b)).toModule where
  carrier := {u | ∃ f : C →L[ℝ] ℝ, ∀ t, f (b t) = u.val t}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,fun t => congrArg₂ (· + ·) (hf t) (hg t)⟩
  smul_mem' := by
    rintro r u ⟨f,hf⟩
    exact ⟨r • f,fun t => congrArg (r • ·) (hf t)⟩

/-- Exact, unreduced bounded cohomology in the specified degree. -/
abbrev EH (b : T →L[ℝ] C) := ↥(Exact b) ⧸ Boundaries b

/-- Kernel of the seminorm in any seminormed space. -/
def nullSpace (G : Type z) [SeminormedAddCommGroup G] [NormedSpace ℝ G] : Submodule ℝ G :=
  (SeparationQuotient.mkCLM ℝ G).toLinearMap.ker

/-- Restriction to a subcomplex via a commuting square of chain maps. -/
def restrictExact (b : T →L[ℝ] C) (b' : T' →L[ℝ] C')
    (i : C →L[ℝ] C') (j : T →L[ℝ] T') (h : ∀ t, i (b t) = b' (j t)) :
    Exact b' →ₗ[ℝ] Exact b where
  toFun := fun u => ⟨u.val.comp j, by
    obtain ⟨f,hf⟩ := u.property
    exact ⟨f.comp i.toLinearMap,fun t => by rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      h, hf, ContinuousLinearMap.comp_apply]⟩⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def restrictEH (b : T →L[ℝ] C) (b' : T' →L[ℝ] C')
    (i : C →L[ℝ] C') (j : T →L[ℝ] T') (h : ∀ t, i (b t) = b' (j t)) :
    EH b' →ₗ[ℝ] EH b :=
  (Boundaries b').liftQ ((Boundaries b).mkQ.comp (restrictExact b b' i j h)) (by
    intro u hu
    obtain ⟨f,hf⟩ := hu
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨f.comp i,fun t => by rw [ContinuousLinearMap.comp_apply,h,hf]; rfl⟩)

/-- The cocycle space may be any intermediate submodule containing exact cochains.
When it is the kernel of the next differential the quotient is bounded cohomology. -/
def incZ (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ)) (h : Exact b ≤ Z) :
    Exact b →L[ℝ] Z :=
  (Exact b).subtypeL.codRestrict Z (fun u => h u.property)

def fullB (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ)) (h : Exact b ≤ Z) : @Submodule ℝ Z Real.semiring
    (inferInstance : SeminormedAddCommGroup Z).toAddCommGroup.toAddCommMonoid
    (inferInstance : NormedSpace ℝ Z).toModule :=
  (Boundaries b).map (incZ b Z h).toLinearMap

abbrev Full (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ)) (h : Exact b ≤ Z) :=
  ↥Z ⧸ fullB b Z h

end
end ZeroSeminorm
