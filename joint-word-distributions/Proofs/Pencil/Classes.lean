module
public import Proofs.Pencil.Generic
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

abbrev Source (K : Type) [Field K] (r : ℕ) := {b : Family K r // clean b}
def related (K : Type) [Field K] (r : ℕ) : Setoid (Source K r) where
  r b c := Nonempty (Box b.val ≃* Box c.val)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Types (K : Type) [Field K] (r : ℕ) := Quotient (related K r)
def rep (i : Types K r) := i.out.val
def cls (b : Source K r) : Types K r := Quotient.mk (related K r) b

theorem rep_clean (i : Types K r) : clean (rep i) := i.out.property

theorem distinct (i j : Types K r) (e : Box (rep i) ≃* Box (rep j)) : i = j :=
  Quotient.out_equiv_out.mp (show Nonempty (Box (rep i) ≃* Box (rep j)) from ⟨e⟩)

theorem rep_iso (b : Source K r) : Nonempty (Box b.val ≃* Box (rep (cls b))) := by
  have hh : Nonempty (Box (rep (cls b)) ≃* Box b.val) :=
    Quotient.mk_out (s := related K r) b
  exact hh.map MulEquiv.symm

theorem family_size [Finite K] (r : ℕ) :
    Nat.card (Family K r) = Nat.card K ^ ((2*r+1).choose 2 * 3) := by
  have h := form_card K _ _ (space_dim K r)
  rw [card_hom K (Three K) (Form K (Space K r)),show finrank K (Three K) = 3 by simp [Three],
    mul_comm, pow_mul,← card_space K,h,pow_mul]

theorem class_bound [Finite K]
    (transport : ∀ b : Source K r,
      ∃ (P : End K (Space K r)) (T : End K (Normal K)),
        Function.Injective P ∧ Carries b.val (rep (cls b)) P T) :
    num (clean (K := K) (r := r)) * (Nat.card K-1) ≤
      Nat.card (Types K r) * Nat.card K ^ ((2*r+1)^2+9) := by
  choose P T hP hT using transport
  let : Finite (End K (Space K r)) := Module.finite_of_finite K
  let : Finite (End K (Normal K)) := Module.finite_of_finite K
  let enc (x : Source K r × Kˣ) :=
    (cls x.1,x.2.val • P x.1,(x.2.val⁻¹)^2 • T x.1)
  have he : Function.Injective enc := by
    rintro ⟨b,u⟩ ⟨c,v⟩ h
    obtain ⟨hc,hu,hv⟩ : cls b = cls c ∧ u.val • P b = v.val • P c ∧
        (u.val⁻¹)^2 • T b = (v.val⁻¹)^2 • T c := by simpa [enc] using h
    have hh := rescale (hT b) u
    rw [hc,hu,hv] at hh
    have hbc : b = c := Subtype.ext (carries_unique hh (rescale (hT c) v))
    subst c
    have hp : P b ≠ 0 := by
      intro e
      obtain ⟨x,hx⟩ := exists_ne (0 : Space K r)
      exact hx (hP b (by simp [e]))
    exact Prod.ext rfl (Units.ext (smul_left_injective K hp hu))
  have hh := Nat.card_le_card_of_injective enc he
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_units,card_hom K,card_hom K,
    space_dim,show finrank K (Normal K) = 3 by simp [Normal,Three],← pow_add] at hh
  rw [sq]
  exact hh

end WordTests.Pencil
