module

public import Proofs.Support
public import Proofs.Overlaps

@[expose] public noncomputable section

namespace FoxPolytopes

open Monoid MonoidAlgebra

variable {A H : Type} [Group A] [CommGroup H]

/-- Every cyclic rotation of either orientation begins with different factors.
The separate nontriviality condition excludes identity syllables. -/
def reduced (w : List (Syll A)) :=
  (∀ s ∈ w, embed s ≠ 1) ∧
  ∀ s t u, occurs w (s::t::u) → color s ≠ color t

lemma gaps_nontrivial {l : List A} (h : (oriented l).Nodup) : (1:A) ∉ l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [oriented,List.nodup_cons,List.nodup_cons] at h
    intro he
    rcases List.mem_cons.mp he with he|he
    · subst p; simp at h
    · exact ih h.2.2 he

lemma y_nontrivial (a z : A) (s : Bool) (l : List (A × Bool)) :
    Sum.inr (1:Cyclic) ∉ trail a z s l := by
  induction l generalizing a s with
  | nil =>
    simp [trail]
    intro h
    have := congrArg Multiplicative.toAdd h
    cases s <;> simp [sign] at this
  | cons p l ih =>
    obtain ⟨x,t⟩ := p
    simp [trail,ih]
    intro h
    have := congrArg Multiplicative.toAdd h
    cases s <;> simp [sign] at this

lemma cycle_reduced {l : List (A × Bool)} (hd : (oriented (gaps l)).Nodup) :
    reduced (cycle l) := by
  constructor
  · intro s hs he
    rcases s with a|n
    · have h : a = 1 := Coprod.inl_injective (N:=Cyclic) (he.trans (map_one _).symm)
      apply gaps_nontrivial hd
      rw [← marks_cycle,in_marks,← h]
      exact hs
    · have h : n = 1 := Coprod.inr_injective (M:=A) (he.trans (map_one _).symm)
      subst n
      match l with
      | [] => contradiction
      | (a,s)::k => exact y_nontrivial a a s k hs
  · intro s t u hu
    obtain ⟨b,hb⟩ := color_pattern hu
    cases e : l.length <;> cases b <;> simp [e,pattern] at hb <;> simp [hb]

def notFactor (r : Free A) :=
  (∀ (g : Free A) (a : A), r ≠ g * Coprod.inl a * g⁻¹) ∧
  (∀ (g : Free A) (z : Cyclic), r ≠ g * Coprod.inr z * g⁻¹)

lemma conjugate_derivative {l : List (A × Bool)} {d : Free A → RingOf (Final l)}
    (hd : IsFox (quotient l) d) (g : Free A)
    (h : relator l = g * y A * g⁻¹) : d (relator l) = of ℤ (Final l) (quotient l g) := by
  have he := (congrArg (quotient l) h.symm).trans (kills_relator l)
  rw [map_mul,map_inv,mul_inv_eq_one] at he
  have hi := hd.2.2 g g⁻¹
  rw [mul_inv_cancel,hd.one] at hi
  rw [congrArg d h,hd.2.2,he,hd.2.2,hd.2.1,mul_one,add_right_comm,← hi,zero_add]

lemma not_in_factor {l : List (A × Bool)} {V : Finset H} {π : A →* H}
    (hV : 2 ≤ V.card) (hl : prescribes π V l) :
    notFactor (relator l) := by
  have hh := abelian_relator l Coprod.snd
  rw [hl.2.2.1,zpow_one,y,Coprod.snd_apply_inr] at hh
  constructor
  · intro g a he
    rw [he,map_mul,map_mul,Coprod.snd_apply_inl,mul_one,map_inv,mul_inv_cancel] at hh
    have := congrArg Multiplicative.toAdd hh
    simp at this
  · intro g z he
    rw [he,map_mul,map_mul,Coprod.snd_apply_inr,map_inv,mul_comm _ z,mul_assoc,
      mul_inv_cancel,mul_one] at hh
    subst z
    obtain ⟨d,hd⟩ := exists_fox (quotient l)
    have hs := (support_formula hl hd).2.1
    rw [conjugate_derivative hd _ he,of_apply,coeff_single] at hs
    rw [← hs] at hV
    classical
    simp at hV

end FoxPolytopes
