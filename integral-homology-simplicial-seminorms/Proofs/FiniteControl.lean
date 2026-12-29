module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.Order.Filter.AtTopBot.Finite

@[expose] public section

namespace ZeroSeminorm.FiniteControl

open Filter
open scoped Classical
noncomputable section

variable {ι : Type} {L : Filter ι} {K : ι → Type} [∀ i, Group (K i)]
  {A B G : Type} [Group A] [Group B] [Group G]

/-- Every equation with fixed arguments holds eventually. -/
def Local (L : Filter ι) (f : ∀ i, G → K i) : Prop :=
  ∀ x y, ∀ᶠ i in L, f i (x*y) = f i x * f i y

def Tracks (L : Filter ι) (f : ∀ i, G → K i) (g : ∀ i, G →* K i) : Prop :=
  ∀ x, ∀ᶠ i in L, g i x = f i x

def Correctible (G : Type) [Group G] : Prop :=
  ∀ {ι : Type} (L : Filter ι) {K : ι → Type} [∀ i, Group (K i)] (f : ∀ i, G → K i),
    Local L f → ∃ g, Tracks L f g

variable {f : ∀ i, G → K i}

theorem Local.comp (hf : Local L f) (j : A →* G) :
    Local L (fun i => f i ∘ j) := by
  intro x y
  simpa only [Function.comp_apply,map_mul] using hf (j x) (j y)

theorem Local.unit (hf : Local L f) : ∀ᶠ i in L, f i 1 = 1 := by
  filter_upwards [hf 1 1] with i hi
  rwa [one_mul,eq_comm,mul_eq_left] at hi

theorem Local.inv (hf : Local L f) (x : G) : ∀ᶠ i in L, f i x⁻¹ = (f i x)⁻¹ := by
  filter_upwards [hf x⁻¹ x,hf.unit] with i hi he
  rw [inv_mul_cancel,he] at hi
  exact eq_inv_of_mul_eq_one_left hi.symm

def eval {α : Type} (π : FreeGroup α →* G) (f : ∀ i, G → K i) (i : ι) : FreeGroup α →* K i :=
  FreeGroup.lift fun a => f i (π (FreeGroup.of a))

theorem Local.words (hf : Local L f) {α : Type} (π : FreeGroup α →* G) :
    Tracks L (fun i => f i ∘ π) (eval π f) := by
  intro w
  induction w using FreeGroup.induction_on with
  | one => simpa [Tracks] using hf.unit.mono (fun _ h => h.symm)
  | of a => exact Eventually.of_forall fun _ => FreeGroup.lift_apply_of
  | inv_of a ih =>
    filter_upwards [hf.inv (π (FreeGroup.of a)),ih] with i hi he
    rw [map_inv,he,Function.comp_apply,Function.comp_apply,map_inv,hi]
  | mul u v hu hv =>
    filter_upwards [hf (π u) (π v),hu,hv] with i hi h₁ h₂
    simp only [map_mul,h₁,h₂,Function.comp_apply,hi]

theorem of_fp [fp : Group.IsFinitelyPresented G] : Correctible G := by
  obtain ⟨n,π,hπ,R,hR,he⟩ := fp.out
  intro ι L K _ f hf
  have hh : ∀ᶠ i in L, π.ker ≤ (eval π f i).ker := by
    have hr : ∀ᶠ i in L, ∀ w ∈ R, eval π f i w = 1 := by
      refine (eventually_all_finite hR).mpr ?_
      intro w hw
      have hk : π w = 1 := by
        rw [← MonoidHom.mem_ker,← he]
        exact Subgroup.subset_normalClosure hw
      filter_upwards [hf.words π w,hf.unit] with i hi ha
      rw [hi,Function.comp_apply,hk,ha]
    exact hr.mono (fun i hi => he ▸ Subgroup.normalClosure_le_normal (fun w hw => hi w hw))
  let g (i : ι) := if h : π.ker ≤ (eval π f i).ker then
      π.liftOfSurjective hπ ⟨eval π f i,h⟩ else (1 : G →* K i)
  refine ⟨g,fun x => ?_⟩
  obtain ⟨w,rfl⟩ := hπ x
  filter_upwards [hh,hf.words π w] with i hi hw
  unfold g
  rw [dite_eq_left hi,MonoidHom.liftOfRightInverse_comp_apply]
  exact hw

theorem fp [Group.FG G] (h : Correctible G) : Group.IsFinitelyPresented G := by
  obtain ⟨α,hα,π,hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹Group.FG G›
  let ι := Finset π.ker
  let rel (i : ι) := Subtype.val '' (i : Set π.ker)
  let N (i : ι) := Subgroup.normalClosure (rel i)
  let p (i : ι) := QuotientGroup.mk' (N i)
  have he (u v) (hu : π u = π v) : ∀ᶠ i in atTop, p i u = p i v := by
    let r : π.ker := ⟨u⁻¹*v,by rw [MonoidHom.mem_ker,map_mul,map_inv,hu,inv_mul_cancel]⟩
    filter_upwards [eventually_ge_atTop ({r} : ι)] with i hi
    apply QuotientGroup.eq.mpr
    exact Subgroup.subset_normalClosure ⟨r,hi (Finset.mem_singleton_self _),rfl⟩
  have hsurj := hπ
  choose s hs using hsurj
  let f (i : ι) (x : G) := p i (s x)
  have hf : Local atTop f := by
    intro x y
    simpa only [f,map_mul] using he (s (x*y)) (s x*s y) (by simp [hs])
  obtain ⟨g,hg⟩ := h atTop f hf
  have ht : ∀ᶠ i in atTop, ∀ a : α, g i (π (FreeGroup.of a)) = p i (FreeGroup.of a) := by
    apply eventually_all.mpr
    intro a
    filter_upwards [hg (π (FreeGroup.of a)),he _ _ (hs (π (FreeGroup.of a)))] with i hi hw
    exact hi.trans hw
  obtain ⟨i,hi⟩ := ht.exists
  have hi' : (g i).comp π = p i := FreeGroup.ext_hom _ _ hi
  apply Group.IsFinitelyPresented.of_surjective π hπ
  refine ⟨rel i,(i.finite_toSet.image _),le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w,_,rfl⟩
    exact w.property
  · change π.ker ≤ N i
    rw [← QuotientGroup.ker_mk' (N i)]
    change π.ker ≤ (p i).ker
    rw [← hi']
    intro w hw
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hw,map_one]

end
end ZeroSeminorm.FiniteControl
