module
public import Proofs.Estimates

@[expose] public section
open List Function
namespace SpectralRadii
open Stacks

abbrev Color := Fin 5
abbrev Base := Equiv.Perm (Stack Color)

noncomputable section
open Classical

def generator (i : Color) : Base := Involutive.toPerm _ (flip_invol i)

def emptyStack : Stack Color := ⟨[],by simp⟩

theorem generator_ne (i : Color) : generator i ≠ 1 := by
  intro h
  have e : (flip i emptyStack).val = [] :=
    congrArg (fun σ : Base => (σ emptyStack).val) h
  simp [Stacks.flip,emptyStack] at e

theorem read_stack (a : List Color) (ha : a.IsChain (· ≠ ·)) :
    ((a.map generator).prod emptyStack).val = a := by
  induction a with
  | nil => rfl
  | cons i l ih =>
    change (flip i ((l.map generator).prod emptyStack)).val = i :: l
    have ne : l.head? ≠ some i := by
      cases l with
      | nil => simp
      | cons j l => simpa using (isChain_cons_cons.mp ha).1.symm
    rw [Stacks.flip,dite_eq_right (by rw [ih ha.tail]; exact ne)]
    exact congrArg (List.cons i) (ih ha.tail)

def motion (e : Color ↪ Letter) (i : Letter) : Base :=
  if i ∈ Set.range e then generator (invFun e i) else 1

@[simp] theorem moving (e : Color ↪ Letter) (i : Color) : motion e (e i) = generator i := by
  simp [motion,leftInverse_invFun e.injective i]

theorem displacement (e : Color ↪ Letter) (a : List Color) :
    disp (motion e) (a.map e) = (a.map generator).prod := by
  induction a with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem color_reduced (e : Color ↪ Letter) (a : List Color) (ha : a.IsChain (· ≠ ·)) :
    Reduced (motion e) (a.map e) := by
  constructor
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    rw [moving]; exact generator_ne _
  · rw [isChain_map]
    exact ha.imp fun _ _ h => e.injective.ne h

theorem decode (e : Color ↪ Letter) (l : List Letter) (h : Reduced (motion e) l) :
    ∃ a : List Color, a.IsChain (· ≠ ·) ∧ l = a.map e := by
  have hr (i) (hi : i ∈ l) : i ∈ Set.range e := by
    by_contra ht
    exact h.1 i hi (by simp [motion,ht])
  have he : l = (l.map (invFun e)).map e := by
    rw [map_map]
    exact (List.map_id _).symm.trans (map_congr_left fun i hi => (invFun_eq
      (hr i hi)).symm)
  refine ⟨_,?_,he⟩
  have hc := h.2
  rw [he,isChain_map] at hc
  exact hc.imp fun _ _ ne eq => ne (congrArg e eq)

theorem marked_tree (e : Color ↪ Letter) : TreeMarking (motion e) where
  invol i := by
    unfold motion; split
    · exact Equiv.Perm.ext (flip_invol _)
    · simp
  unique a b ha hb he := by
    obtain ⟨w,hw,rfl⟩ := decode _ _ ha
    obtain ⟨v,hv,rfl⟩ := decode _ _ hb
    rw [displacement,displacement] at he
    have : w = v := by rw [← read_stack w hw,← read_stack v hv,he]
    rw [this]

end
end SpectralRadii
