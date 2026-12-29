module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public noncomputable section

namespace PadicBetti.Power

abbrev L (A : Type) := List (A × Bool)

open FreeGroup
variable {A : Type}

lemma overlap {a b : L A} (ha : IsReduced a) (hb : IsReduced b) :
    ∃ r s t, a = r ++ invRev s ∧ b = s ++ t ∧ IsReduced (r ++ t) := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact ⟨[],[],b,rfl,rfl,hb⟩
  | append_singleton a x ih =>
    by_cases h : IsReduced (a ++ [x] ++ b)
    · exact ⟨a++[x],[],b,by simp [invRev],rfl,h⟩
    cases b with
    | nil => simp [ha] at h
    | cons y b =>
      have he : ¬ (x.1 = y.1 → x.2 = y.2) := by
        intro g
        apply h
        apply List.IsChain.append ha hb
        simpa
      obtain ⟨r,s,t,e,f,g⟩ := ih (b:=b) (ha.infix (List.prefix_append _ _).isInfix)
        (hb.infix ⟨[y],[],by simp⟩)
      have hh : invRev [y] = [x] := by
        rcases x with ⟨i,u⟩; rcases y with ⟨j,v⟩
        cases u <;> cases v <;> simp [invRev] at he ⊢ <;> exact he.symm
      exact ⟨r,y::s,t,by rw [invRev_cons,hh,e,List.append_assoc],by rw [f]; rfl,g⟩

lemma app (a b : L A) : mk (a++b) = mk a * mk b := rfl
lemma rev (a : L A) : mk (invRev a) = (mk a)⁻¹ := rfl

variable [DecidableEq A]

lemma split_mul (x y : FreeGroup A) :
    ∃ a b c, x.toWord = a ++ invRev b ∧ y.toWord = b ++ c ∧
      (x*y).toWord = a ++ c := by
  obtain ⟨a,b,c,h,g,e⟩ := overlap (isReduced_toWord (x:=x)) (isReduced_toWord (x:=y))
  have eq : x*y = mk (a++c) := by
    calc
      _ = mk x.toWord * mk y.toWord := by rw [mk_toWord,mk_toWord]
      _ = _ := by rw [h,g,app,app,rev,app,mul_assoc,inv_mul_cancel_left]
  exact ⟨a,b,c,h,g,by rw [eq,toWord_mk,e.reduce_eq]⟩

omit [DecidableEq A] in
lemma precedes {a b c : L A} (h : a <+: c) (g : b <+: c)
    (l : a.length ≤ b.length) : a <+: b := by
  rcases List.prefix_or_prefix_of_prefix h g with h|h
  · exact h
  · exact (h.eq_of_length (le_antisymm h.length_le l)) ▸ List.prefix_refl _

lemma dilemma {x : FreeGroup A} (y : FreeGroup A) {a b : L A} (h : x.toWord = a ++ b) :
    a <+: (x*y).toWord ∨ invRev b <+: y.toWord := by
  obtain ⟨r,s,t,e,f,g⟩ := split_mul x y
  rw [g,f]
  have hr : r <+: x.toWord := ⟨_,e.symm⟩
  rcases List.prefix_or_prefix_of_prefix (show a <+: x.toWord from ⟨b,h.symm⟩) hr with h₁|h₁
  · exact Or.inl (h₁.trans (List.prefix_append _ _))
  obtain ⟨u,hu⟩ := h₁
  rw [← hu,List.append_assoc,e] at h
  have he := List.append_cancel_left h
  have he' := congrArg invRev he
  rw [invRev_invRev,invRev_append] at he'
  right
  rw [he',List.append_assoc]; exact List.prefix_append _ _

end PadicBetti.Power
