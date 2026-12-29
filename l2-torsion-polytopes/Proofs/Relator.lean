module

public import Proofs.Fox
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public noncomputable section

namespace FoxPolytopes

open Monoid

variable {A H D : Type} [Group A] [CommGroup H] [CommGroup D]

def factor (p : A × Bool) : Free A := Coprod.inl p.1 * y A ^ sign p.2 * (Coprod.inl p.1)⁻¹

def relator (l : List (A × Bool)) : Free A := (l.map factor).prod

abbrev Kernel (l : List (A × Bool)) := Subgroup.normalClosure {relator l}
abbrev Final (l : List (A × Bool)) := Free A ⧸ Kernel l
def quotient (l : List (A × Bool)) : Free A →* Final l := QuotientGroup.mk' (Kernel l)
def base (l : List (A × Bool)) : A →* Final l := (quotient l).comp Coprod.inl

@[simp] lemma relator_nil : relator ([] : List (A × Bool)) = 1 := rfl
@[simp] lemma relator_cons (a : A × Bool) (l : List (A × Bool)) :
    relator (a :: l) = factor a * relator l := rfl

@[simp] lemma kills_y (l : List (A × Bool)) :
    Coprod.fst (relator l) = 1 := by
  induction l <;> simp [factor,y, *]

def retract (l : List (A × Bool)) : Final l →* A :=
  QuotientGroup.lift _ Coprod.fst (Subgroup.normalClosure_le_normal (by
    rintro g (rfl : g = relator l)
    exact kills_y l))

@[simp] lemma ret_quot (l : List (A × Bool)) (x : Free A) :
    retract l (quotient l x) = Coprod.fst x := rfl

@[simp] lemma ret_base (l : List (A × Bool)) (a : A) : retract l (base l a) = a :=
  by simp [base]

lemma kills_relator (l : List (A × Bool)) : quotient l (relator l) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))

lemma abelian_relator (l : List (A × Bool)) (f : Free A →* D) :
    f (relator l) = f (y A) ^ total l := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    rw [relator_cons,map_mul,ih]
    simp only [factor,map_mul,map_zpow,map_inv,total,List.map_cons,List.sum_cons,zpow_add]
    rw [mul_comm (f (Coprod.inl p.1)),mul_assoc _ (f (Coprod.inl p.1)),mul_inv_cancel,mul_one]

lemma nonpower {l : List (A × Bool)} (ht : total l = 1) (g : Free A) (n : ℕ)
    (h : relator l = g^n) : n = 1 := by
  have he := abelian_relator l Coprod.snd
  rw [h,map_pow,ht,zpow_one,y,Coprod.snd_apply_inr] at he
  have hh := congrArg Multiplicative.toAdd he
  simp at hh
  have hd : (n : ℤ) ∣ 1 := ⟨_,hh.symm⟩
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast hd)

lemma abelian_factor {l : List (A × Bool)} (ht : total l = 1) (φ : Final l →* D) :
    φ = (φ.comp (base l)).comp (retract l) := by
  have h := abelian_relator l (φ.comp (quotient l))
  rw [MonoidHom.comp_apply,kills_relator,map_one,ht,zpow_one] at h
  have he : φ.comp (quotient l) =
      ((φ.comp (base l)).comp (retract l)).comp (quotient l) := by
    apply free_ext
    · intro a; simp [base]
    · rw [← h]
      simp [y]
  apply MonoidHom.ext
  intro g
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Kernel l) g
  exact DFunLike.congr_fun he x

def AbelianMap (π : A →* H) :=
  Function.Surjective π ∧ ∀ (C : Type) [CommGroup C] (f : A →* C), ∃ g : H →* C, g.comp π = f

lemma abelian_inherited {l : List (A × Bool)} (ht : total l = 1)
    {π : A →* H} (hπ : AbelianMap π) : AbelianMap (π.comp (retract l)) := by
  refine ⟨hπ.1.comp (Function.LeftInverse.surjective (show Function.LeftInverse (retract l)
    (base l) from ret_base l)),?_⟩
  intro C _ φ
  obtain ⟨g,hg⟩ := hπ.2 C (φ.comp (base l))
  exact ⟨g, (congrArg (fun f : A →* C => f.comp (retract l)) hg).trans
    (abelian_factor ht φ).symm⟩

end FoxPolytopes
