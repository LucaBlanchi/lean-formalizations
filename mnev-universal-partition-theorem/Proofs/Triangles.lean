module

public import Proofs.Sync
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sum

@[expose] public noncomputable section

namespace Mnev
open Side
variable {X J K : Type}

abbrev E (X J : Type) := Label X (Wing J)
def bar (x : X) : E X J := .inl (.some x)
def tip : E X J := .inl .none
def pole : E X J := .inr .none
def aux (j : J) (i : Side) : E X J := .inr (some (j,i))

def control (R : K → X) (F : K → J) (k : K) : Fin 3 → E X J :=
  ![bar (R k),aux (F k) D,aux (F k) B]

def Has {α : Type} (a b c u : α) : Prop := u = a ∨ u = b ∨ u = c

def Ordinary (R : K → X) (F : K → J) (a b c : E X J) : Prop :=
  ∀ k, ¬(Has a b c (bar (R k)) ∧ Has a b c (aux (F k) B) ∧ Has a b c (aux (F k) D))

lemma Ordinary.rot {a b c : E X J} {R : K → X} {F : K → J} (h : Ordinary R F a b c) :
    Ordinary R F b c a := by
  intro k hk
  apply h k
  have t : ∀ u, Has b c a u → Has a b c u := by unfold Has; tauto
  exact ⟨t _ hk.1,t _ hk.2.1,t _ hk.2.2⟩

lemma Ordinary.avoid {x : X} {i : J} {s t : Side} {R : K → X} {F : K → J}
    (h : Ordinary R F (bar x) (aux i s) (aux i t)) :
    ¬((∃ k, F k = i ∧ R k = x) ∧ Forbidden s t) := by
  rintro ⟨⟨k,rfl,rfl⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact h k ⟨.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
  · exact h k ⟨.inl rfl,.inr (.inr rfl),.inr (.inl rfl)⟩

lemma Ordinary.distinct {a b c : E X J} {R : K → X} {F : K → J}
    (h : ¬ Ordinary R F a b c) :
    (∃ k, a = bar (R k) ∧
      (b = aux (F k) D ∧ c = aux (F k) B ∨ b = aux (F k) B ∧ c = aux (F k) D)) ∨
    (∃ k, b = bar (R k) ∧
      (c = aux (F k) D ∧ a = aux (F k) B ∨ c = aux (F k) B ∧ a = aux (F k) D)) ∨
    (∃ k, c = bar (R k) ∧
      (a = aux (F k) D ∧ b = aux (F k) B ∨ a = aux (F k) B ∧ b = aux (F k) D)) := by
  unfold Ordinary at h
  push Not at h
  obtain ⟨k,hk⟩ := h
  rcases hk with ⟨rfl|rfl|rfl,hb,hd⟩ <;>
    simp only [Has,bar,aux,
      reduceCtorEq,false_or,or_false] at hb hd <;>
    rcases hb with rfl|rfl <;> simp at hd <;> subst_vars <;>
    first | exact .inl ⟨k,rfl,.inl ⟨rfl,rfl⟩⟩ | exact .inl ⟨k,rfl,.inr ⟨rfl,rfl⟩⟩
          | exact .inr (.inl ⟨k,rfl,.inl ⟨rfl,rfl⟩⟩) | exact .inr (.inl ⟨k,rfl,.inr ⟨rfl,rfl⟩⟩)
          | exact .inr (.inr ⟨k,rfl,.inl ⟨rfl,rfl⟩⟩) | exact .inr (.inr ⟨k,rfl,.inr ⟨rfl,rfl⟩⟩)

def diagram (x : X → ℝ) (q : J → Quad) (a : J → Scale) : E X J → H := plane x (liftW q a)

def Signs (p : E X J → H) (i j k : E X J) := tri (p i) (p j) (p k)

def Align (R : K → X) (F : K → J) (p : E X J → H)
    (σ : K → Ordering) (S : E X J → Prop) (q : E X J → H) : Prop :=
  (∀ a b c, S a → S b → S c → Ordinary R F a b c → Signs q a b c = Signs p a b c) ∧
  ∀ k, S (bar (R k)) → S (aux (F k) D) → S (aux (F k) B) →
    Signs q (bar (R k)) (aux (F k) D) (aux (F k) B) = σ k

lemma Align.agree {R : K → X} {F : K → J} {p q r : E X J → H}
    {σ : K → Ordering} {S T : E X J → Prop} (hq : Align R F p σ S q) (hr : Align R F p σ T r)
    {a b c : E X J} (sa : S a) (sb : S b) (sc : S c) (ta : T a) (tb : T b) (tc : T c) :
    Signs q a b c = Signs r a b c := by
  by_cases e : Ordinary R F a b c
  · rw [hq.1 a b c sa sb sc e,hr.1 a b c ta tb tc e]
  have tmp {u v w : E X J} (su : S u) (sv : S v) (sw : S w) (tu : T u) (tv : T v) (tw : T w)
      (k : K) (hu : u = bar (R k))
      (hv : v = aux (F k) D ∧ w = aux (F k) B ∨ v = aux (F k) B ∧ w = aux (F k) D) :
      tri (q u) (q v) (q w) = tri (r u) (r v) (r w) := by
    subst u
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (hq.2 k su sv sw).trans (hr.2 k tu tv tw).symm
    · have h : tri (q (bar (R k))) (q (aux (F k) D)) (q (aux (F k) B)) =
          tri (r (bar (R k))) (r (aux (F k) D)) (r (aux (F k) B)) :=
        (hq.2 k su sw sv).trans (hr.2 k tu tw tv).symm
      rw [rot,rot (r _),swap,swap (r _),← rot (q (bar _)),← rot (r (bar _)),h]
  unfold Signs
  rcases Ordinary.distinct e with ⟨k,h,t⟩|⟨k,h,t⟩|⟨k,h,t⟩
  · exact tmp sa sb sc ta tb tc k h t
  · rw [rot,rot (r _),tmp sb sc sa tb tc ta k h t]
  · rw [← rot (q c),← rot (r c),tmp sc sa sb tc ta tb k h t]

variable [LinearOrder X] [Fintype J]

lemma frame_agree {R : K → X} {F : K → J}
    {x x' : X → ℝ} {a a' : J → Scale} {q q' : J → Quad} {L L' : ℝ} {S : E X J → Prop}
    (d : Shadow level x (liftW q a) L) (d' : Shadow level x' (liftW q' a') L')
    (h : ∀ i, Fit L L' x x' (fun b => S (bar b)) (fun s => S (aux i s))
      (fun b => ∃ k, F k = i ∧ R k = b) (q i) (q' i))
    (i j k : E X J) (si : S i) (sj : S j) (sk : S k) (e : Ordinary R F i j k) :
    Signs (diagram x q a) i j k = Signs (diagram x' q' a') i j k := by
  have zp : ∀ j, (liftW q a j).x = 0 ↔ (liftW q' a' j).x = 0 := by
    rintro (_|⟨u,v⟩)
    · rfl
    simp [liftW,point_x]
  have mix {b : Option X} {u v : Wing J} (sb : S (.inl b))
      (su : S (.inr u)) (sv : S (.inr v)) (t : Ordinary R F (.inl b) (.inr u) (.inr v)) :
      tri (horiz x b) (liftW q a u) (liftW q a v) =
      tri (horiz x' b) (liftW q' a' u) (liftW q' a' v) := by
    apply match_one d d' zp
    rcases u with _|⟨u,s⟩ <;> rcases v with _|⟨v,w⟩ <;> simp only [level] <;> intro eq
    · rw [rot,rot (horiz x' b),dup,dup]
    · exact False.elim ((height_lt v).ne' eq)
    · exact False.elim ((height_lt u).ne eq)
    obtain rfl := height_inj eq
    have z := (h u).sync (a u) (a' u) su sv
    cases b with
    | none => exact z.infinity
    | some b => exact z.matchP b ⟨sb,t.avoid⟩
  simp only [Signs,diagram]
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;> simp only [plane,Sum.elim_inl,Sum.elim_inr]
  · cases i <;> cases j <;> cases k <;> simp [horiz,tri,det,P,I]
  · rw [← rot (liftW q a k),← rot (liftW q' a' k),rot (liftW q a k),rot (liftW q' a' k),
      rot,rot (horiz x' i),two_base d d']
  · exact two_base d d' i k j
  · exact mix si sj sk e
  · rw [← rot (horiz x k),← rot (horiz x' k),two_base d d']
  · rw [rot,rot (liftW q' _ _),mix sj sk si e.rot]
  · rw [← rot (horiz x k),← rot (horiz x' k),mix sk si sj e.rot.rot]
  · apply match_off d d' zp (fun z => S (.inr z)) _ _ si sj sk
    · rintro (_|⟨u,s⟩) (_|⟨v,w⟩) su sv eq
      · exact sync_self.toMatchPair (x := x) (x' := x') (U := fun _ => True)
      · exact False.elim ((height_lt v).ne' eq)
      · exact False.elim ((height_lt u).ne eq)
      obtain rfl := height_inj (show height u = height v from eq)
      exact ((h u).sync (a u) (a' u) su sv).toMatchPair
    · rintro (_|⟨u,s⟩) (_|⟨v,w⟩) (_|⟨l,m⟩) _ _ _ uv vl
      · rfl
      · exact False.elim ((height_lt l).ne' vl)
      · exact False.elim ((height_lt v).ne' uv)
      · exact False.elim ((height_lt v).ne' uv)
      · exact False.elim ((height_lt u).ne uv)
      · exact False.elim ((height_lt u).ne uv)
      · exact False.elim ((height_lt v).ne vl)
      obtain rfl := height_inj (show height u = height v from uv)
      obtain rfl := height_inj (show height u = height l from vl)
      exact (q u).internal (a u) (q' u) (a' u) s w m

end Mnev
