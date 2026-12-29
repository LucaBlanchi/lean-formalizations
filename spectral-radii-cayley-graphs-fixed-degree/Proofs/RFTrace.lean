module
public import Proofs.ClosedEdges

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

variable {X Y : Type} {R : X → X → Prop} {T : Y → Y → Prop}

theorem maps (f : X → Y) {l : List X} (h : Erases R l)
    (hf : ∀ a ∈ l, ∀ b ∈ l, R a b → T (f a) (f b)) : Erases T (l.map f) := by
  have H := h.lift (S := fun a b => T (f a) (f b)) hf
  clear h hf
  induction H with
  | empty => exact .empty
  | cancel a b c x hb _ ih =>
    simp only [List.map_append,List.map_cons] at ih ⊢
    refine .cancel _ _ _ _ ?_ ih
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact hb z hz

theorem reflect_word [Nonempty X] (f : X → Y) {l : List X} (hi : InjOn f {a | a ∈ l})
    (hf : ∀ a ∈ l, ∀ b ∈ l, T (f a) (f b) → R a b)
    (h : Erases T (l.map f)) : Erases R l := by
  let g := invFunOn f {a | a ∈ l}
  have he (a) (ha : a ∈ l) : g (f a) = a := hi.leftInvOn_invFunOn ha
  have eq : (l.map f).map g = l := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun a ha => he a ha)).trans (List.map_id _)
  rw [← eq]
  apply maps _ h
  intro u hu v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  rw [he a ha,he b hb]
  exact hf a ha b hb

variable {H : Type} [Group H]

theorem maps_edges {E : Set G} (f : G →* H) {a b : G} (h : edge E a b) :
    edge (f '' E) (f a) (f b) := by
  unfold edge
  rw [← map_inv,← map_mul,← map_inv,← map_mul]
  exact h.imp (mem_image_of_mem _) (mem_image_of_mem _)

theorem finite_edges (n : ℕ) (x : Bits) (l : List Root)
    (h : ¬ Erases (edge (edgeSet n x)) l) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : Root →* H),
      ¬ Erases (edge (f '' edgeSet n x)) (l.map f) := by
  let E := edgeSet n x
  let A := {a | a ∈ l}
  have ha : A.Finite := List.finite_toSet _
  let B := (fun p : Root × Root => p.1⁻¹*p.2) '' (A ×ˢ A)
  obtain ⟨H,_,_,p,hp⟩ := finite_inj A ha
  obtain ⟨K,_,_,q,hq⟩ := product_tests B ((ha.prod ha).image _)
    (fun a g => a ∉ E ∧ ∃ e ∈ E, g = a⁻¹*e) (by
      intro a _
      by_cases hh : a ∈ E
      · exact ⟨Unit,inferInstance,inferInstance,1,by simp [hh]⟩
      obtain ⟨L,_,_,f,hf⟩ := closed n x a hh
      refine ⟨L,inferInstance,inferInstance,f,?_⟩
      rintro _ ⟨_,e,he,rfl⟩ he'
      rw [map_mul,map_inv] at he'
      exact hf ⟨e,he,(eq_of_inv_mul_eq_one he').symm⟩)
  let f := p.prod q
  have he (a : Root) (ha : a ∈ B) (h : f a ∈ f '' E) : a ∈ E := by
    obtain ⟨e,he,eq⟩ := h
    have hh : q e = q a := congrArg Prod.snd eq
    by_contra hn
    exact hq a ha (a⁻¹*e) ⟨hn,e,he,rfl⟩ (by simp [hh])
  refine ⟨_,inferInstance,inferInstance,f,fun hw => h (reflect_word f
    (fun _ hx _ hy he => hp hx hy (congrArg Prod.fst he)) ?_ hw)⟩
  intro a ha b hb
  unfold edge
  rw [← map_inv,← map_mul,← map_inv,← map_mul]
  exact Or.imp (he _ ⟨(a,b),⟨ha,hb⟩,rfl⟩) (he _ ⟨(b,a),⟨hb,ha⟩,rfl⟩)

theorem actual_edges (n : ℕ) (x : Bits) :
    Root.subtype '' edgeSet n x = (levels n).selection x := by
  ext a
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,(pos_val _ _).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,pos_val _ _⟩

abbrev key (j : Letter) := (columns true).u j

def ctrl (n : ℕ) (x : Bits) := small (letterMark (columns true) ((levels n).selection x))

theorem ctrl_mark (n : ℕ) (x : Bits) : Mark (ctrl n x) :=
  small_mark _ (real_distinct _ _ (layout_realized true)).1
    (real_distinct _ _ (layout_realized true)).2 (mark_sq _ _)

theorem ctrl_id (n : ℕ) (x : Bits) (w : List Letter) :
    (w.map (ctrl n x)).prod = 1 ↔
      (∀ j, disp (projected j) w = 1) ∧
      (∀ j, Erases (edge (edgeSet n x)) (traceAt (projected j) (key j) 1 w)) := by
  rw [ctrl,small_id]
  change disp _ _ = 1 ↔ _
  rw [real_mark _ _ rfl,Columns.closes,← actual_edges]
  constructor
  · rintro ⟨_,hd,ht⟩
    refine ⟨fun j => Subtype.ext ((proj_disp _ _).trans (hd j)),fun j => ?_⟩
    apply reflect_word (T := edge (Root.subtype '' edgeSet n x)) Root.subtype
      Subtype.val_injective.injOn
    · intro a _ b _
      unfold edge
      rw [← map_inv,← map_mul,← map_inv,← map_mul]
      simp only [Set.mem_image,Subgroup.coe_subtype,Subtype.val_inj,exists_eq_right]
      exact id
    · rw [proj_trace];exact ht j
  · rintro ⟨hd,ht⟩
    refine ⟨by simp [columns],fun j => ?_,fun j => ?_⟩
    · rw [← proj_disp,hd];rfl
    · have h := maps (T := edge (Root.subtype '' edgeSet n x)) Root.subtype (ht j)
        (fun _ _ _ _ => maps_edges _)
      rw [proj_trace] at h;exact h

end
end SpectralRadii.Walk
