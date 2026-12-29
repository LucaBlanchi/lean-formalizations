module

public import Proofs.Cancel

@[expose] public noncomputable section

namespace PadicBetti.Power

open FreeGroup Filter

abbrev Sign (I : Type) := I × Bool
def flip {I : Type} (j : Sign I) : Sign I := (j.1,!j.2)

variable {I A : Type}

/-- The letter r_i occurs positively exactly once around each loop i.
Its successor distinguishes the two cyclic orientations. -/
structure Pattern (I A : Type) where
  r : I → A
  s : I → A
  block : Sign I → L A
  lead : Sign I → L A
  back : Sign I → L A
  rinj : Function.Injective r
  clean : ∀ i j, r i ≠ s j
  layout : ∀ j, block j = lead j ++ (r j.1,true)::(s j.1,j.2)::back j
  first : ∀ i j, (r i,true) ∉ lead j
  last : ∀ i j, (r i,true) ∉ back j
  cyclic : ∀ j, IsCyclicallyReduced (block j)
  dual : ∀ j, block (flip j) = invRev (block j)

def copies (w : L A) (n : ℕ) := (List.replicate n w).flatten

lemma copies_succ (w : L A) (n : ℕ) : copies w (n+1) = w ++ copies w n := by
  simp [copies,List.replicate_succ]

lemma copies_add (w : L A) (n m : ℕ) : copies w (n+m) = copies w n ++ copies w m := by
  simp only [copies,List.replicate_add,List.flatten_append]

lemma copies_length (w : L A) (n : ℕ) : (copies w n).length = n*w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies_succ,List.length_append,ih,Nat.succ_mul,add_comm]

lemma copies_mk (w : L A) (n : ℕ) : mk (copies w n) = (mk w)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ,app,ih,pow_succ']

lemma copies_inv (w : L A) (n : ℕ) : invRev (copies w n) = copies (invRev w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ,invRev_append,ih,copies_add]; simp [copies]

namespace Pattern

variable (P : Pattern I A)

def elem (j : Sign I) := FreeGroup.mk (P.block j)

def W (i : I) := P.elem (i,true)

lemma inverse (j : Sign I) : P.elem (flip j) = (P.elem j)⁻¹ := by
  rw [elem,P.dual,rev]; rfl

lemma long (j : Sign I) (k : ℕ) : k ≤ (copies (P.block j) k).length := by
  rw [copies_length,P.layout]
  exact Nat.le_mul_of_pos_right _ (by simp)

lemma long_prefix (j : Sign I) (k : ℕ) :
    (copies (P.block j) k ++ P.lead j) ++ [(P.r j.1,true),(P.s j.1,j.2)] <+:
      copies (P.block j) (k+1) := by
  rw [copies_add]
  refine ⟨P.back j,?_⟩
  simp [copies,P.layout j]

lemma display {j : Sign I} {k : ℕ} {a : L A} {i : I} {s : A × Bool}
    (h : a ++ [(P.r i,true),s] <+: copies (P.block j) k) :
    i=j.1 ∧ s=(P.s j.1,j.2) ∧ ∃ t, a = copies (P.block j) t ++ P.lead j := by
  induction k generalizing a with
  | zero => have := h.length_le; simp [copies] at this
  | succ k ih =>
    rw [copies_succ] at h
    obtain ⟨u,hu⟩ := h
    rw [List.append_assoc] at hu
    rcases List.append_eq_append_iff.mp hu with ⟨b,hb,hb'⟩|⟨b,hb,hb'⟩
    · cases b with
      | nil =>
        simp at hb hb'
        subst a
        obtain ⟨e,g,t,ht⟩ := ih (a:=[]) ⟨u,hb'⟩
        exact ⟨e,g,t+1,by rw [copies_succ,List.append_assoc,← ht,List.append_nil]⟩
      | cons x b =>
        rw [List.cons_append] at hb'
        have e : x=(P.r i,true) := (List.cons.inj hb').1.symm
        subst x
        rw [P.layout] at hb
        rcases List.append_eq_append_iff.mp hb with ⟨c,hc,hc'⟩|⟨c,hc,hc'⟩
        · cases c with
          | nil =>
            simp at hc hc'
            have hx := (List.cons.inj hb').2
            rw [← hc'.2,List.cons_append] at hx
            exact ⟨P.rinj hc'.1.symm,(List.cons.inj hx).1,0,by simp [copies,hc]⟩
          | cons z c =>
            have hh := (List.cons.inj hc').2
            have he : (P.r i,true) ∈ (P.s j.1,j.2)::P.back j := by rw [hh]; simp
            rcases List.mem_cons.mp he with h|h
            · exact (P.clean i _ (congrArg Prod.fst h)).elim
            · exact (P.last i j h).elim
        · cases c with
          | nil =>
            simp at hc hc'
            have hx := (List.cons.inj hb').2
            rw [hc'.2,List.cons_append] at hx
            exact ⟨P.rinj hc'.1,(List.cons.inj hx).1,0,by simp [copies,hc]⟩
          | cons z c =>
            have e : z = (P.r i,true) := (List.cons.inj hc').1.symm
            exact (P.first i j (by rw [hc,← e]; simp)).elim
    · obtain ⟨e,g,t,ht⟩ := ih (a:=b) ⟨u,by rw [List.append_assoc,← hb']⟩
      exact ⟨e,g,t+1,by rw [copies_succ,List.append_assoc,hb,ht]⟩

end Pattern
end PadicBetti.Power
