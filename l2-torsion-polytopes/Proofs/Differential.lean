module

public import Proofs.Relator

@[expose] public noncomputable section

namespace FoxPolytopes

open Monoid MonoidAlgebra

variable {A G H : Type} [Group A] [Group G] [CommGroup H]

def term (ρ : Free A →* G) (p : A × Bool) :=
  if p.2 then ρ (Coprod.inl p.1) else ρ (Coprod.inl p.1) * (ρ (y A))⁻¹

def terms (ρ : Free A →* G) : G → List (A × Bool) → List (G × Bool)
  | _, [] => []
  | g, p::l => (g * term ρ p,p.2) :: terms ρ (g * ρ (factor p)) l

def signed (L : List (G × Bool)) : RingOf G :=
  (L.map (fun p => single p.1 (sign p.2))).sum

variable {ρ : Free A →* G} {d : Free A → RingOf G} (h : IsFox ρ d)
include h

lemma IsFox.one : d 1 = 0 := by
  simpa using h.1 1

lemma IsFox.inv : d (y A)⁻¹ = -(of ℤ G (ρ (y A))⁻¹) := by
  have hh := h.2.2 (y A)⁻¹ (y A)
  rw [inv_mul_cancel,h.one,h.2.1,mul_one,map_inv] at hh
  exact eq_neg_of_add_eq_zero_left hh.symm

lemma IsFox.compute (p : A × Bool) : d (factor p) = single (term ρ p) (sign p.2) := by
  unfold factor
  rw [h.2.2,h.2.2,← map_inv,h.1,h.1,mul_zero,add_zero,zero_add]
  rcases p with ⟨a,_|_⟩
  · simp [sign,term,h.inv,of_apply,single_mul_single]
  · simp [sign,term,h.2.1,of_apply]

lemma IsFox.expansion (l : List (A × Bool)) (g : G) :
    of ℤ G g * d (relator l) = signed (terms ρ g l) := by
  induction l generalizing g with
  | nil => simp [h.one,signed,terms]
  | cons p l ih =>
    rw [relator_cons,h.2.2,h.compute,mul_add,← mul_assoc,← map_mul,ih]
    simp [of_apply,single_mul_single,signed,terms]

lemma IsFox.formula (l : List (A × Bool)) : d (relator l) = signed (terms ρ 1 l) := by
  simpa only [map_one,one_mul] using h.expansion l 1

omit h

lemma projection (l : List (A × Bool)) (π : A →* H) (g : Final l)
    (hg : retract l g = 1) (k : List (A × Bool)) :
    (terms (quotient l) g k).map (project (π.comp (retract l))) = k.map (project π) := by
  induction k generalizing g with
  | nil => rfl
  | cons p k ih =>
    rw [terms,List.map_cons,List.map_cons,ih]
    · cases p with
      | mk a s => cases s <;> simp [term,project,hg,y]
    · simp [hg,factor,y]

end FoxPolytopes
