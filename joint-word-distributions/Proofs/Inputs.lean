module
public import Proofs.Shift
public import Proofs.Probe

@[expose] public section
noncomputable section
namespace WordTests
open Finset Function
open scoped Classical
variable {G H Q : Type} [Group G] [Group H] [Group Q] {r s : ℕ}

theorem contained (x : Fin s → G) (K : Subgroup G) :
    (FreeGroup.lift x).range ≤ K ↔ ∀ i, x i ∈ K := by
  constructor
  · intro h i
    exact h ⟨FreeGroup.of i,FreeGroup.lift_apply_of⟩
  · intro h
    let y : Fin s → K := fun i => ⟨x i,h i⟩
    have e : FreeGroup.lift x = K.subtype.comp (FreeGroup.lift y) := by
      apply FreeGroup.ext_hom; intro i
      rw [FreeGroup.lift_apply_of,MonoidHom.comp_apply,FreeGroup.lift_apply_of]; rfl
    rw [e]
    rintro a ⟨w,rfl⟩
    exact (FreeGroup.lift y w).property

def inputEquiv (K : Subgroup G) (s : ℕ) :
    {x : Fin s → G // (FreeGroup.lift x).range ≤ K} ≃ (Fin s → K) where
  toFun x i := ⟨x.val i,(contained _ K).mp x.property i⟩
  invFun y := ⟨fun i => (y i).val,(contained _ K).mpr (fun i => (y i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def epiEquiv (a : H ≃* G) (Q : Type) [Group Q] : Epi G Q ≃ Epi H Q where
  toFun p := ⟨p.val.comp a.toMonoidHom,p.property.comp a.surjective⟩
  invFun p := ⟨p.val.comp a.symm.toMonoidHom,p.property.comp a.symm.surjective⟩
  left_inv p := Subtype.ext (MonoidHom.ext (fun x => by simp))
  right_inv p := Subtype.ext (MonoidHom.ext (fun x => by simp))

theorem score_eq (a : H ≃* G) (Q : Type) [Group Q] (r : ℕ) :
    score r Q G = score r Q H := by
  simp only [score,power,epis,Nat.card_congr (epiEquiv a Q),Nat.card_congr a.toEquiv]

variable [Finite G] [Finite H]

theorem to_top (K : Subgroup G) (h : Nat.card K = Nat.card G) : K = ⊤ := by
  have he : Surjective K.subtype := ((Nat.bijective_iff_injective_and_card K.subtype).mpr
    ⟨Subtype.val_injective,h⟩).surjective
  exact top_unique fun g _ => by obtain ⟨x,rfl⟩ := he g; exact x.property

theorem count_inputs (K : Subgroup G) (s : ℕ) [Fintype (Fin s → G)] (c : ℝ) :
    (∑ x : Fin s → G, if (FreeGroup.lift x).range ≤ K then c else 0) = c * (Nat.card K : ℝ)^s := by
  let P := fun x : Fin s → G => (FreeGroup.lift x).range ≤ K
  rw [← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype P,
    ← Nat.card_eq_fintype_card,Nat.card_congr (inputEquiv K s),card_power,mul_comm]
  rfl

theorem exponential [Fintype (Subgroup G)] (Q : Type) [Group Q] (r s : ℕ) :
    power s G * statistic G Q r s =
    series (weight (fun K : Subgroup G => score r Q K)) (fun K => Nat.card K) s := by
  let := Fintype.ofFinite (Fin s → G)
  let a := fun K : Subgroup G => score r Q K
  unfold statistic
  rw [← card_power,← total_avg,total_sum]
  have e (x : Fin s → G) : score r Q (FreeGroup.lift x).range =
      ∑ K, if (FreeGroup.lift x).range ≤ K then weight a K else 0 := by
    rw [← sum_filter]
    exact (weights a _).symm
  simp only [e]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun K _ => count_inputs K s _

omit [Finite G] in
theorem top_weight [Fintype (Subgroup G)] (Q : Type) [Group Q] (r : ℕ) :
    weight (fun K : Subgroup G => score r Q K) ⊤ = score r Q G := by
  rw [weight_eq]
  simp [above,score_eq (Subgroup.topEquiv (G := G)) Q r]

end WordTests
