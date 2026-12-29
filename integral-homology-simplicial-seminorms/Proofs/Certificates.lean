module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

namespace ZeroSeminorm.Words

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- A semidecider, given by a primitive recursive checker with a finite certificate. -/
def CE (p : α → Prop) : Prop :=
  ∃ (T : Type) (_ : Primcodable T) (q : α × T → Prop),
    PrimrecPred q ∧ ∀ x, p x ↔ ∃ t, q (x,t)

theorem basic {p : α → Prop} (hp : PrimrecPred p) : CE p :=
  ⟨ℕ,inferInstance,_,hp.comp Primrec.fst, fun _ => ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩⟩

namespace CE

theorem of_iff {p q : α → Prop} (hp : CE p) (e : ∀ a, p a ↔ q a) : CE q :=
  funext (fun a => propext (e a)) ▸ hp

theorem comp {p : β → Prop} {f : α → β} (hp : CE p) (hf : Primrec f) :
    CE (fun a => p (f a)) := by
  obtain ⟨T,_,q,hq,e⟩ := hp
  exact ⟨T,inferInstance,_,hq.comp ((hf.comp Primrec.fst).pair Primrec.snd),fun a => e (f a)⟩

theorem and {p q : α → Prop} (hp : CE p) (hq : CE q) : CE (fun a => p a ∧ q a) := by
  obtain ⟨T,_,r,hr,e⟩ := hp
  obtain ⟨S,_,s,hs,d⟩ := hq
  refine ⟨T × S,inferInstance,_,(hr.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))).and
    (hs.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))),?_⟩
  intro a
  simp only [e,d]
  exact ⟨fun ⟨⟨t,h⟩,⟨u,k⟩⟩ => ⟨(t,u),h,k⟩,fun ⟨⟨t,u⟩,h,k⟩ => ⟨⟨t,h⟩,⟨u,k⟩⟩⟩

theorem ex {p : α × β → Prop} (hp : CE p) : CE (fun a => ∃ b, p (a,b)) := by
  obtain ⟨T,_,q,hq,e⟩ := hp
  refine ⟨β × T,inferInstance,_,hq.comp ((Primrec.fst.pair
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)),?_⟩
  intro a
  exact ⟨fun ⟨b,h⟩ => let ⟨t,w⟩ := (e _).mp h; ⟨(b,t),w⟩,
    fun ⟨⟨b,t⟩,h⟩ => ⟨b,(e _).mpr ⟨t,h⟩⟩⟩

omit [Primcodable α] [Primcodable β] in
private theorem list_aux (l : List α) (R : α × β → Prop) :
    (∀ a ∈ l, ∃ t, R (a,t)) ↔ ∃ m : List (α × β), m.map Prod.fst = l ∧ ∀ b ∈ m, R b := by
  constructor
  · intro h
    induction l with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons a l ih =>
      obtain ⟨t,g⟩ := h a (by simp)
      obtain ⟨m,e,f⟩ := ih (fun b hb => h b (by simp [hb]))
      exact ⟨(a,t)::m,by simp [e],List.forall_mem_cons.mpr ⟨g,f⟩⟩
  · rintro ⟨m,rfl,g⟩ a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨b.2,g _ hb⟩

theorem allList {p : α × β → Prop} {l : β → List α} (hp : CE p) (hl : Primrec l) :
    CE (fun x => ∀ a ∈ l x, p (a,x)) := by
  obtain ⟨T,_,q,hq,e⟩ := hp
  have E : PrimrecRel (fun (b : α × T) (x : β) => q ((b.1,x),b.2)) :=
    (hq.comp ((Primrec.fst.comp Primrec.fst |>.pair Primrec.snd).pair
      (Primrec.snd.comp Primrec.fst))).primrecRel
  have H : Primrec₂ (fun (_ : β × List (α × T)) (b : α × T) => b.1) :=
    Primrec₂.mk (Primrec.fst.comp Primrec.snd)
  refine ⟨List (α × T),inferInstance,_,
    (Primrec.eq.comp (Primrec.list_map Primrec.snd H)
      (hl.comp Primrec.fst)).and (E.forall_mem_list.comp Primrec.snd Primrec.fst),?_⟩
  intro x
  simp only [e]
  exact list_aux (l x) (fun b => q ((b.1,x),b.2))

end CE

theorem perm_test (α : Type) [Primcodable α] [DecidableEq α] :
    PrimrecRel (fun (l m : List α) => l.Perm m) := by
  have c : Primrec₂ (fun (l : List α) a => l.count a) := by
    refine (Primrec.list_length.comp₂ (Primrec.eq.listFilter)).of_eq ?_
    intro l a
    rw [List.count_eq_length_filter]
    congr 2
  have r : PrimrecRel (fun (a : α) (p : List α × List α) => p.1.count a = p.2.count a) :=
    (Primrec.eq.comp (c.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (c.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).primrecRel
  refine ((r.forall_mem_list.comp (Primrec.list_append.comp Primrec.fst Primrec.snd)
    Primrec.id).primrecRel).of_eq ?_
  intro l m
  rw [List.perm_iff_count]
  refine ⟨fun h a => ?_,fun h a _ => h a⟩
  by_cases ha : a ∈ l ++ m
  · exact h a ha
  · simp only [List.mem_append,not_or] at ha
    rw [List.count_eq_zero_of_not_mem ha.1,List.count_eq_zero_of_not_mem ha.2]

end ZeroSeminorm.Words
