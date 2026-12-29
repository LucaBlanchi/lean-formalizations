module
public import Proofs.Transport

@[expose] public section
noncomputable section
namespace WordTests
open Function Finset
open scoped Classical
variable {G H Q : Type} [Group G] [Group H] [Group Q]

def multiplicity (G Q : Type) [Group G] [Group Q] :=
  Nat.card {N : Normal G // Nonempty (Factor N ≃* Q)}

def send (p : Σ N : Normal G, Factor N ≃* Q) : Epi G Q :=
  ⟨p.2.toMonoidHom.comp (down p.1),p.2.surjective.comp (down_onto _)⟩

theorem send_ker (p : Σ N : Normal G, Factor N ≃* Q) :
    (send p).val.ker = p.1.val := by
  ext x
  change p.2 (down p.1 x) = 1 ↔ x ∈ p.1.val
  rw [← map_one p.2,p.2.injective.eq_iff,down_one]

theorem send_bijective : Bijective (send (G := G) (Q := Q)) := by
  constructor
  · rintro ⟨N,e⟩ ⟨M,f⟩ h
    have eq : N = M := Subtype.ext ((send_ker ⟨N,e⟩).symm.trans
      ((congrArg (fun t : Epi G Q => t.val.ker) h).trans (send_ker ⟨M,f⟩)))
    subst M
    have : e = f := by
      ext y
      obtain ⟨x,rfl⟩ := down_onto N y
      exact DFunLike.congr_fun (congrArg Subtype.val h) x
    rw [this]
  · rintro ⟨t,ht⟩
    refine ⟨⟨⟨t.ker,inferInstance⟩,QuotientGroup.quotientKerEquivOfSurjective t ht⟩,?_⟩
    exact Subtype.ext (MonoidHom.ext (fun x => rfl))

def isoCoset (e : G ≃* Q) : (G ≃* Q) ≃ (Q ≃* Q) where
  toFun f := e.symm.trans f
  invFun f := e.trans f
  left_inv f := by ext; simp
  right_inv f := by ext; simp

variable [Finite G] [Finite H] [Finite Q]

theorem epi_formula : epis G Q = multiplicity G Q * Nat.card (Q ≃* Q) := by
  let := Fintype.ofFinite (Normal G)
  have he (N : Normal G) : Nat.card (Factor N ≃* Q) =
      if Nonempty (Factor N ≃* Q) then Nat.card (Q ≃* Q) else 0 := by
    split
    · rename_i h
      exact Nat.card_congr (isoCoset h.some)
    · rename_i h
      have : IsEmpty (Factor N ≃* Q) := not_nonempty_iff.mp h
      simp
  rw [epis,← Nat.card_congr (Equiv.ofBijective _ (send_bijective (G := G) (Q := Q))),Nat.card_sigma]
  simp only [he]
  rw [← sum_filter,sum_const,smul_eq_mul,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  rfl

theorem mult_of_epi (h : epis G Q = epis H Q) : multiplicity G Q = multiplicity H Q := by
  rw [epi_formula,epi_formula] at h
  let : Nonempty (Q ≃* Q) := ⟨MulEquiv.refl _⟩
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

omit [Finite H] [Finite Q] in
theorem multiplicity_congr (G : Type) [Group G] (e : H ≃* Q) :
    multiplicity G H = multiplicity G Q := by
  have he (N : Normal G) : Nonempty (Factor N ≃* H) ↔ Nonempty (Factor N ≃* Q) :=
    ⟨fun ⟨f⟩ => ⟨f.trans e⟩,fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩
  unfold multiplicity
  simp only [he]

theorem mult_pos (N : Normal G) : 0 < multiplicity G (Factor N) := by
  let : Nonempty {M : Normal G // Nonempty (Factor M ≃* Factor N)} := ⟨⟨N,⟨MulEquiv.refl _⟩⟩⟩
  exact Nat.card_pos

end WordTests
