module

public import Proofs.Alternation

@[expose] public noncomputable section

namespace FoxPolytopes

open List Classical

variable {A : Type} [Group A]

def complement (s t : Syll A) : List (Syll A) :=
  if s = t then [] else
    match s,t with
    | .inl a,.inl b => [.inl (a*b⁻¹)]
    | .inr a,.inr b => [.inr (a*b⁻¹)]
    | _,_ => []

/-- A cyclic permutation of either orientation with the initial syllable optionally
split across the ends. Even trivial choices of the new initial syllable are allowed. -/
def weak (w r : List (Syll A)) :=
  ∃ (s t : Syll A) (u : List (Syll A)), occurs w (s::u) ∧ color s = color t ∧
    r = t :: (u ++ complement s t)

/-- The last syllable can merge in a weak reduction, so we impose no condition on it. -/
def overlap {B : Type} (p r : List B) := p.dropLast <+: r

lemma weak_length {l : List (A × Bool)} {s : Syll A} {u : List (Syll A)}
    (hw : occurs (cycle l) (s::u)) (t : Syll A) :
    2*l.length ≤ (t :: (u ++ complement s t)).length := by
  have he : (s::u).length = 2*l.length := by
    rcases hw with hw|hw
    · exact hw.perm.length_eq.symm.trans (cycles_length l)
    · rw [← hw.perm.length_eq,dual,List.length_map,List.length_reverse,cycles_length]
  simp only [List.length_cons,List.length_append] at *
  omega

lemma two_intact {l : List (A × Bool)} (hl : 15 ≤ l.length)
    {r : List (Syll A)} (hr : weak (cycle l) r) {x y z : Syll A} {p : List (Syll A)}
    (e : r = x :: y :: z :: p) :
    ∃ (s : Syll A) (u : List (Syll A)), occurs (cycle l) (s::y::z::u) ∧
      r = x :: y :: z :: (u ++ complement s x) := by
  obtain ⟨s,t,u,hw,_,rfl⟩ := hr
  have hu : 2 ≤ u.length := by
    have hh := weak_length hw s
    simp [complement] at hh
    omega
  match u with
  | [] | [_] => simp at hu
  | a::b::u =>
    simp only [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,rfl,rfl,_⟩ := e
    exact ⟨s,u,hw,rfl⟩

lemma common_initial {l : List (A × Bool)} (hl : 15 ≤ l.length)
    (hd : (oriented (gaps l)).Nodup) {r r' : List (Syll A)}
    (hr : weak (cycle l) r) (hr' : weak (cycle l) r')
    {x y z : Syll A} {p p' : List (Syll A)}
    (e : r = x::y::z::p) (e' : r' = x::y::z::p') : r = r' := by
  obtain ⟨s,u,h,h₁⟩ := two_intact hl hr e
  obtain ⟨t,v,k,h₂⟩ := two_intact hl hr' e'
  have eq := locate_cons hd h k
  simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h₁.trans h₂.symm

def small (w : List (Syll A)) :=
  ∀ (r r' p : List (Syll A)), weak w r → weak w r' → r ≠ r' →
    overlap p r → overlap p r' → p.length ≤ 3 ∧ 6*p.length < r.length

theorem short_pieces {l : List (A × Bool)} (hl : 15 ≤ l.length)
    (hd : (oriented (gaps l)).Nodup) : small (cycle l) := by
  intro r r' p hr hr' hne hp hp'
  have h : p.length ≤ 3 := by
    match p with
    | [] | [_] | [_,_] | [_,_,_] => simp
    | x::y::z::a::p =>
      obtain ⟨t,ht⟩ := hp
      obtain ⟨t',ht'⟩ := hp'
      simp only [List.dropLast_cons_cons,List.cons_append] at ht ht'
      exact (hne (common_initial hl hd hr hr' ht.symm ht'.symm)).elim
  obtain ⟨s,t,u,hw,_,rfl⟩ := hr
  have := weak_length hw t
  exact ⟨h,by omega⟩

end FoxPolytopes
