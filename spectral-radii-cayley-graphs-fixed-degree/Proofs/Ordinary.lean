module
public import Proofs.Bundle
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

open List
abbrev Face := Option Color
def slot : Face → Letter
  | none => 32
  | some i => place i

theorem slot_inj : Injective slot := by
  rintro (_|i) (_|j) <;> simp [slot,place_ne,Ne.symm (place_ne _),place_inj.eq_iff]

theorem slot_allowed (i : Letter) : i ∈ (columns false).allowed ↔ i ∈ range slot := by
  change i ∈ insert (32 : Letter) (range place) ↔ _
  constructor
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some j,rfl⟩
  rintro ⟨_|j,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j,rfl⟩

theorem allowed_word (w : List Face) : ∀ i ∈ w.map slot, i ∈ (columns false).allowed := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact (slot_allowed _).mpr ⟨j,rfl⟩

def six (D : Set Base) : Face → Wheels Base := letterMark (columns false) D ∘ slot
abbrev sixGroup (D : Set Base) := Subgroup.closure (range (six D))
def sixMark (D : Set Base) := small (six D)

theorem proj_slot (i : Color) : projected 0 (slot (some i)) = move i := by
  apply Subtype.ext
  change (columns true).s 0 (place i) = generator i
  simpa only [ite_true,sub_zero] using ((layout_realized true).2.2.2 0).2.1 i

theorem proj_zero : projected 0 (slot none) = 1 := Subtype.ext ((columns true).idle 0)

theorem six_mark (D : Set Base) : Mark (sixMark D) := by
  have move_eq (i : Color) : (columns false).s 0 (slot (some i)) = generator i := by
    exact congrArg Subtype.val (proj_slot i)
  have toggle_ne : six D none ≠ 1 := by
    intro he
    have H := congrArg (fun (t : Wheels Base) => (t 0 (1,1)).2) he
    change (forward (columns false) D 0 (slot none) (1,1)).2 = 1 at H
    rw [forward,ite_eq_left (show slot none = (columns false).u 0 from rfl)] at H
    have hn := Stacks.grow (R := edge D) (w := [1]) (by
      rintro ⟨a,b,c,x,he,_⟩
      have hh := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega)
    have hx := hn.1 1
    simp at H
    simp [Stacks.run,H,Stacks.zeroStore] at hx
  let f (t : Wheels Base) := (t 0 (1,1)).1
  have main (i : Color) : f (six D (some i)) = generator i := by
    change (forward (columns false) D 0 (slot (some i)) (1,1)).1 = _
    have hn : slot (some i) ≠ (columns false).u 0 := place_ne i
    rw [forward,ite_eq_right hn];simp [move_eq]
  have idle : f (six D none) = 1 := by
    change (forward (columns false) D 0 (slot none) (1,1)).1 = _
    rw [forward,ite_eq_left (show slot none = (columns false).u 0 from rfl)]
  refine small_mark _ ?_ ?_ (fun _ => mark_sq _ _ _)
  · rintro (_|i) (_|j) h
    · rfl
    · exact (generator_ne _ ((main j).symm.trans ((congrArg f h).symm.trans idle))).elim
    · exact (generator_ne _ ((main i).symm.trans ((congrArg f h).trans idle))).elim
    · exact congrArg some ((layout_realized true).1 ((main i).symm.trans ((congrArg f h).trans (main j))))
  · rintro (_|i)
    · exact toggle_ne
    · exact fun h => generator_ne i ((main i).symm.trans (congrArg f h))

theorem six_close (D : Set Base) (w : List Face) :
    (w.map (sixMark D)).prod = 1 ↔ (columns false).closes D (w.map slot) := by
  rw [sixMark,small_id,← real_mark_allowed _ _ _ (allowed_word w)]
  simp [disp,six]

theorem six_id (n : ℕ) (x : Bits) (w : List Face) :
    (w.map (sixMark ((levels n).selection x))).prod = 1 ↔
      disp (projected 0) (w.map slot) = 1 ∧
      Erases (edge (edgeSet n x)) (traceAt (projected 0) (key 0) 1 (w.map slot)) := by
  rw [six_close,Columns.closes,← actual_edges]
  constructor
  · rintro ⟨_,hd,ht⟩
    refine ⟨Subtype.ext ((proj_disp _ _).trans (hd 0)),?_⟩
    apply reflect_word (T := edge (Root.subtype '' edgeSet n x)) Root.subtype
      Subtype.val_injective.injOn
    · intro a _ b _
      unfold edge
      rw [← map_inv,← map_mul,← map_inv,← map_mul]
      simp only [Set.mem_image,Subgroup.coe_subtype,Subtype.val_inj,exists_eq_right]
      exact id
    · rw [proj_trace];exact ht 0
  · rintro ⟨hd,ht⟩
    refine ⟨allowed_word w,fun j => ?_,fun j => ?_⟩
    · exact (proj_disp 0 _).symm.trans (congrArg Subtype.val hd)
    · have h := maps (T := edge (Root.subtype '' edgeSet n x)) Root.subtype ht
        (fun _ _ _ _ => maps_edges _)
      rw [proj_trace] at h;exact h

theorem six_rf (n : ℕ) (x : Bits) : Group.ResiduallyFinite (sixGroup ((levels n).selection x)) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g hg
  obtain ⟨w,rfl⟩ := (six_mark _).word g
  rw [ne_eq,six_id] at hg
  by_cases hd : disp (projected 0) (w.map slot) = 1
  · have hi := fun h => hg ⟨hd,h⟩
    obtain ⟨H,_,_,f,hf⟩ := finite_edges n x _ hi
    obtain ⟨K,_,_,L,hs,hc,hn⟩ := detect_word (fun _ _ h => Or.symm h) _ hf
    obtain ⟨F,hF⟩ := lift_mark (six_mark ((levels n).selection x)) (T := wheel f L 0 hs ∘ slot)
      (fun a => Equiv.ext (spin_sq f L 0 hs _)) (by
        intro u hu
        obtain ⟨h1,h2⟩ := (six_id _ _ _).mp hu
        simpa only [List.map_map] using wheel_relation f L 0 hs hc _ h1 h2)
    refine ⟨_,inferInstance,inferInstance,F,?_⟩
    intro e
    rw [hF] at e
    have hh := spin_eval f L 0 hs (w.map slot) 1 1 1
    rw [List.map_map,e,hd] at hh
    simp at hh
    exact hn (by rw [List.map_map];exact hh.symm)
  · obtain ⟨H,_,_,q,hq⟩ := finite_test _ hd
    obtain ⟨F,hF⟩ := lift_mark (six_mark ((levels n).selection x))
      (T := projected 0 ∘ slot) (fun _ => proj_sq 0 _)
      (fun u hu => by simpa [disp] using ((six_id _ _ _).mp hu).1)
    refine ⟨_,inferInstance,inferInstance,q.comp F,?_⟩
    rw [MonoidHom.comp_apply,hF]
    simpa [disp] using hq

theorem six_counts (n : ℕ) (x : Bits) (l : ℕ) :
    steps (sixMark ((levels n).selection x)) l 1 =
      counts ((columns false).words (levels n).selection) x l := by
  let D := (levels n).selection x
  let A := Finset.univ.filter (fun w : Fin l → Face => ((ofFn w).map (sixMark D)).prod = 1)
  have he : A.card = ((columns false).words (levels n).selection x l).card := by
    refine Finset.card_bij (fun w _ => slot ∘ w) ?_ ?_ ?_
    · intro w hw
      rw [Columns.mem_words,← map_ofFn]
      exact (six_close _ _).mp (Finset.mem_filter.mp hw).2
    · exact fun a _ b _ h => funext fun i => slot_inj (congrFun h i)
    intro w hw
    rw [Columns.mem_words] at hw
    have ha (i : Fin l) : ∃ j, slot j = w i :=
      (slot_allowed _).mp (hw.1 _ (mem_ofFn.mpr ⟨i,rfl⟩))
    choose v hv using ha
    have hv' : slot ∘ v = w := funext hv
    refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(six_close _ _).mpr ?_⟩,hv'⟩
    rwa [map_ofFn,hv']
  rw [steps_count,counts,← he]
  simp [mass,A,D]

end
end SpectralRadii.Walk
