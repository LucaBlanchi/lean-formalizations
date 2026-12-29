module

public import Proofs.ClosureControl

@[expose] public section

namespace ZeroSeminorm.FiniteControl

open Filter Diagonal Diagonal.Amalgam Monoid.PushoutI
open scoped Classical
noncomputable section

variable {ι : Type} {L : Filter ι} {K : ι → Type} [∀ i, Group (K i)]
  {A B G T H : Type} [Group A] [Group B] [Group G] [Group T] [Group H]
  {f : ∀ i, G → K i}

theorem fp_fg [h : Group.IsFinitelyPresented G] : Group.FG G := by
  obtain ⟨_,_,hπ,_⟩ := h.out
  exact Group.fg_of_surjective hπ

theorem fg_range [Group.FG A] (x : A →* G) : x.range.FG :=
  (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective x.rangeRestrict_surjective)

theorem fg_double [Group.FG A] : Group.FG (Double A) := by
  have he : (inc (E:=A) false).range ⊔ (inc true).range = ⊤ := by
    refine top_unique ?_
    intro x hx
    clear hx
    induction x using Monoid.CoprodI.induction_on with
    | one => exact Subgroup.one_mem _
    | mul _ _ h₁ h₂ => exact Subgroup.mul_mem _ h₁ h₂
    | of t a =>
      cases t
      · exact Subgroup.mem_sup_left (show inc false a ∈ (inc (E:=A) false).range from ⟨a,rfl⟩)
      · exact Subgroup.mem_sup_right (show inc true a ∈ (inc (E:=A) true).range from ⟨a,rfl⟩)
  rw [Group.fg_def,← he]
  exact (fg_range _).sup (fg_range _)

variable (u : H →* A) (v : H →* B)

theorem pushout_generation {P : Subgroup (join u v)}
    (h₁ : ∀ x, enter u v x ∈ P) (h₂ : ∀ y, guest u v y ∈ P) (z : join u v) : z ∈ P := by
  induction z using Monoid.PushoutI.induction_on with
  | of i x =>
    cases i
    · exact h₁ x
    · exact h₂ x
  | base x =>
    rw [← of_apply_eq_base _ false]
    exact h₁ _
  | mul _ _ h₁ h₂ => exact P.mul_mem h₁ h₂

theorem fg_join [Group.FG A] [Group.FG B] : Group.FG (join u v) := by
  have he : (enter u v).range ⊔ (guest u v).range = ⊤ := by
    refine top_unique ?_
    intro z _
    exact pushout_generation u v (fun x => Subgroup.mem_sup_left (show enter u v x ∈
      (enter u v).range from ⟨x,rfl⟩)) (fun y => Subgroup.mem_sup_right (show guest u v y ∈
      (guest u v).range from ⟨y,rfl⟩)) z
  rw [Group.fg_def,← he]
  exact (fg_range _).sup (fg_range _)

theorem matching (x : H) : enter u v (u x) = guest u v (v x) :=
  (of_apply_eq_base (diagram u v) false x).trans (of_apply_eq_base (diagram u v) true x).symm

theorem amalgamate (X : A →* T) (Y : B →* T) (h : ∀ a, X (u a) = Y (v a)) :
    ∃ Z : join u v →* T, (∀ a, Z (enter u v a) = X a) ∧ (∀ b, Z (guest u v b) = Y b) := by
  let F : ∀ i, Two A B i →* T := fun i => by cases i; exact X;exact Y
  have he : ∀ i, (F i).comp (diagram u v i) = X.comp u := by
    rintro (_|_)
    · rfl
    · exact MonoidHom.ext fun a => (h a).symm
  exact ⟨lift F _ he,fun a => lift_of _ _ he (i:=false) a,fun b => lift_of _ _ he (i:=true) b⟩

theorem Lifts.joining [Group.FG H] (hf : Local L f) (z : join u v →* G)
    (hx : Lifts L f (z.comp (enter u v))) (hy : Lifts L f (z.comp (guest u v))) : Lifts L f z := by
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Y,hY⟩ := hy
  have he : ∀ᶠ i in L, ∀ a, X i (u a) = Y i (v a) := by
    apply agree (f:=fun i => (X i).comp u) (g:=fun i => (Y i).comp v)
    intro a
    filter_upwards [hX (u a),hY (v a)] with i hi hj
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hi,hj]
    simp only [Function.comp_apply,MonoidHom.comp_apply,matching]
  let Z (i : ι) := if h : ∀ a, X i (u a) = Y i (v a) then
    (amalgamate u v (X i) (Y i) h).choose else 1
  refine ⟨Z,fun x => ?_⟩
  change x ∈ agreement (hf.comp z) Z
  apply pushout_generation u v _ _ x
  · intro a
    change ∀ᶠ i in L, Z i (enter u v a) = f i _
    filter_upwards [he,hX a] with i hi ha
    unfold Z
    rw [dite_eq_left hi,(amalgamate u v (X i) (Y i) hi).choose_spec.1]
    exact ha
  · intro a
    change ∀ᶠ i in L, Z i (guest u v a) = f i _
    filter_upwards [he,hY a] with i hi ha
    unfold Z
    rw [dite_eq_left hi,(amalgamate u v (X i) (Y i) hi).choose_spec.2]
    exact ha

end
end ZeroSeminorm.FiniteControl
