module
public import Proofs.FiniteStack
@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Stacks

abbrev Root := Subgroup.closure (range generator)
abbrev move := small generator

theorem root_mark : Mark move := small_mark _ (layout_realized true).1 generator_ne
  (fun i => Equiv.ext (flip_invol i))

theorem stack_read {H : Type} [Group H] (r : Color → H) (hr : ∀ i, r i * r i = 1)
    (w : List Color) (z : Stack Color) :
    ((((w.map generator).prod z).val).map r).prod = (w.map r).prod * (z.val.map r).prod := by
  induction w with
  | nil => simp
  | cons i l ih =>
    change ((flip i ((l.map generator).prod z)).val.map r).prod = _
    rw [List.map_cons,List.prod_cons,mul_assoc,← ih]
    generalize (l.map generator).prod z = y
    rcases y with ⟨_|⟨j,l⟩,hy⟩
    · simp [Stacks.flip]
    by_cases h : j = i
    · subst j; simp [Stacks.flip,← mul_assoc,hr]
    · simp [Stacks.flip,h]

theorem root_lift {H : Type} [Group H] (r : Color → H) (hr : ∀ i, r i * r i = 1) :
    ∃ f : Root →* H, ∀ w : List Color, f (w.map move).prod = (w.map r).prod := by
  apply lift_mark root_mark hr
  intro w h
  have hh := stack_read r hr w emptyStack
  rw [(small_id _ _).mp h] at hh
  simpa [emptyStack] using hh.symm

instance root_rf : Group.ResiduallyFinite Root := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g hg
  obtain ⟨w,rfl⟩ := root_mark.word g
  have h : (w.map generator).prod ≠ 1 := fun e => hg ((small_id _ _).mpr e)
  obtain ⟨u,hu⟩ : ∃ u, (w.map generator).prod u ≠ u := by
    by_contra! hh
    exact h (Equiv.ext hh)
  let V := visits generator w u
  have hf : V.Finite := (List.finite_toSet _).image _
  have : Finite V := hf
  let z : V := ⟨u,visits_self _ _ _⟩
  have hs (i : Color) : generator i * generator i = 1 := Equiv.ext (flip_invol i)
  let R := fun i => localized V (generator i) (hs i)
  obtain ⟨f,hf⟩ := root_lift R (fun i => Equiv.ext (clip_sq _ _ (hs i)))
  refine ⟨_,inferInstance,inferInstance,f,?_⟩
  intro e
  rw [hf] at e
  have eq := clipped_path generator hs w V z (Set.Subset.refl _)
  change ((w.map R).prod z).val = (w.map generator).prod u at eq
  rw [e] at eq
  exact hu eq.symm

def pos (L : Code.Levels) (i : ℕ) : Root := ((L.path i).map move).prod

theorem pos_val (L : Code.Levels) (i : ℕ) : (pos L i).val = L.element i := by
  change Root.subtype ((L.path i).map move).prod = _
  rw [map_list_prod,List.map_map]
  rfl

def projected (j i : Letter) : Root :=
  ⟨(columns true).s j i,by
    change motion (slots j) i ∈ Root
    unfold motion
    split
    · exact Subgroup.subset_closure ⟨_,rfl⟩
    · exact Root.one_mem⟩

theorem proj_sq (j i) : projected j i * projected j i = 1 :=
  Subtype.ext (((columns true).tree j).invol i)

theorem proj_disp (j) (w : List Letter) :
    (disp (projected j) w).val = disp ((columns true).s j) w := by
  change Root.subtype (w.map (projected j)).prod = _
  rw [map_list_prod,List.map_map];rfl

theorem proj_trace (j) (w : List Letter) (g : Root) :
    (traceAt (projected j) ((columns true).u j) g w).map Root.subtype =
      traceAt ((columns true).s j) ((columns true).u j) g.val w := by
  induction w generalizing g with
  | nil => rfl
  | cons i l ih =>
    by_cases e : i = (columns true).u j
    · rw [traceAt,ite_eq_left e,List.map_cons,ih,traceAt,ite_eq_left e];rfl
    · rw [traceAt,ite_eq_right e,ih,traceAt,ite_eq_right e];rfl

end
end SpectralRadii.Walk
