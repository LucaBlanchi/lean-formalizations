module

public import Proofs.Prescribe
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Sum

@[expose] public noncomputable section

namespace FoxPolytopes

open Monoid Classical

variable {ι : Type}

abbrev Letters (ι : Type) := Option (Gen ι)

def old (ι : Type) := FreeGroup.map (some : Gen ι → Letters ι) '' relations ι

def symbol : Letters ι → Free (Model ι)
  | none => y _
  | some i => Coprod.inl (PresentedGroup.of i)

def toFree (ι : Type) := FreeGroup.lift (@symbol ι)

lemma toFree_old : (toFree ι).comp (FreeGroup.map (some : Gen ι → Letters ι)) =
    Coprod.inl.comp (PresentedGroup.mk (relations ι)) := by
  apply FreeGroup.ext_hom; intro g
  rfl

lemma old_killed (w : FreeGroup (Letters ι)) (h : w ∈ old ι) : toFree ι w = 1 := by
  obtain ⟨r,hr,rfl⟩ := h
  rw [← MonoidHom.comp_apply,toFree_old,MonoidHom.comp_apply,PresentedGroup.one_of_mem hr,map_one]

def ψ {S : Set (FreeGroup (Letters ι))} (h : old ι ⊆ S) :
    Free (Model ι) →* PresentedGroup S :=
  Coprod.lift (PresentedGroup.map (FreeGroup.map some) (fun _ hw => h ⟨_,hw,rfl⟩))
    (zpowersHom _ (PresentedGroup.of none))

lemma ψ_y {S : Set (FreeGroup (Letters ι))} (h : old ι ⊆ S) :
    ψ h (y _) = PresentedGroup.of none := by
  rw [ψ,y,Coprod.lift_apply_inr,zpowersHom_apply]
  exact zpow_one _

lemma ψ_symbol {S : Set (FreeGroup (Letters ι))} (h : old ι ⊆ S) (i : Letters ι) :
    ψ h (symbol i) = PresentedGroup.of i := by
  cases i with
  | none => exact ψ_y h
  | some i => rfl

lemma ψ_toFree {S : Set (FreeGroup (Letters ι))} (h : old ι ⊆ S) (w : FreeGroup (Letters ι)) :
    ψ h (toFree ι w) = PresentedGroup.mk S w := by
  have H : (ψ h).comp (toFree ι) = PresentedGroup.mk S :=
    FreeGroup.ext_hom _ _ (fun i => by rw [MonoidHom.comp_apply,toFree,FreeGroup.lift_apply_of,ψ_symbol]; rfl)
  exact DFunLike.congr_fun H w

lemma symbol_ext {D : Type} [Group D] {f g : Free (Model ι) →* D}
    (h : ∀ i, f (symbol i) = g (symbol i)) : f = g := by
  apply free_ext
  · have hh : f.comp Coprod.inl = g.comp Coprod.inl :=
      PresentedGroup.ext (fun i => h (some i))
    intro a; exact DFunLike.congr_fun hh a
  exact h none

lemma toFree_surjective (ι : Type) : Function.Surjective (toFree ι) := by
  let f := PresentedGroup.toGroup (old_killed (ι:=ι))
  let g := ψ (show old ι ⊆ old ι from Set.Subset.rfl)
  have he : f.comp g = MonoidHom.id _ := by
    apply symbol_ext (ι:=ι)
    intro i
    rw [MonoidHom.comp_apply]
    unfold g
    rw [ψ_symbol]
    exact PresentedGroup.toGroup.of _
  intro x
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (g x)
  refine ⟨w,?_⟩
  change f (PresentedGroup.mk _ w) = _
  rw [hw]
  exact DFunLike.congr_fun he x

lemma quotient_presentation (l : List (Model ι × Bool)) (w : FreeGroup (Letters ι))
    (hw : toFree ι w = relator l) :
    Nonempty (Final l ≃* PresentedGroup (insert w (old ι))) := by
  let S := insert w (old ι)
  have incl : old ι ⊆ S := Set.subset_insert _ _
  have hr : ψ incl (relator l) = 1 := by
    rw [← hw,ψ_toFree]
    exact PresentedGroup.one_of_mem (Set.mem_insert _ _)
  let f : Final l →* PresentedGroup S := QuotientGroup.lift _ (ψ incl)
    (Subgroup.normalClosure_le_normal (by rintro x (rfl : x = relator l); exact hr))
  let t (i : Letters ι) := quotient l (symbol i)
  have he : FreeGroup.lift t = (quotient l).comp (toFree ι) := by
    apply FreeGroup.ext_hom; intro i
    rw [MonoidHom.comp_apply,toFree,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
  have hh : ∀ r ∈ S, FreeGroup.lift t r = 1 := by
    intro r h
    rw [he,MonoidHom.comp_apply]
    rcases h with e|h
    · change r = w at e
      rw [e,hw,kills_relator]
    · rw [old_killed _ h,map_one]
  let g : PresentedGroup S →* Final l := PresentedGroup.toGroup hh
  have hy : ∀ i, g (PresentedGroup.of i) = quotient l (symbol i) :=
    fun i => PresentedGroup.toGroup.of hh
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_⟩
  · have H : g.comp (ψ incl) = quotient l := by
      apply symbol_ext (ι:=ι)
      intro i
      rw [MonoidHom.comp_apply,ψ_symbol,hy]
    apply MonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Kernel l) x
    exact DFunLike.congr_fun H x
  · apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply,hy]
    exact ψ_symbol incl i

theorem size_bound {ι : Type} [Fintype ι] (l : List (Model ι × Bool)) :
    Fintype.card (Letters ι) = Fintype.card ι + 3 ∧
    ∃ S : Set (FreeGroup (Letters ι)), S.Finite ∧ S.ncard ≤ Fintype.card ι + 2 ∧
      Nonempty (Final l ≃* PresentedGroup S) := by
  obtain ⟨w,hw⟩ := toFree_surjective ι (relator l)
  have hr : (relations ι).Finite := (Set.finite_range _).insert _
  refine ⟨by simp [Letters,Gen]; omega,insert w (old ι),(hr.image _).insert _,?_,
    quotient_presentation l w hw⟩
  have hb : (Set.range (@loop ι)).ncard ≤ Fintype.card ι := by
    simpa using Set.ncard_image_le (f:=@loop ι) (s:=Set.univ)
  have h₁ : (relations ι).ncard ≤ _ := Set.ncard_insert_le _ (Set.range (@loop ι))
  have h₂ : (old ι).ncard ≤ _ := Set.ncard_image_le hr
  have h₃ := Set.ncard_insert_le w (old ι)
  omega

end FoxPolytopes
