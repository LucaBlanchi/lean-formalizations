module
public import Proofs.Fit
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}

variable {A : Submodule (ZMod p) (K × K)} {B : AddSubgroup (Z p)}
namespace Fit
variable (F : Fit D d e A B)
@[simp] theorem one : F.f 1 = 1 := F.fix 1 π_one
@[simp] theorem center (z : Z p) : F.f (cen D d z) = cen D e z := F.fix _ (π_cen z)

theorem inv (x : D.G d) (hx : x.π ∈ A) : F.f x⁻¹ = (F.f x)⁻¹ := by
  apply mul_left_cancel (a := F.f x)
  rw [← F.mul _ _ hx (by rw [π_inv]; exact A.neg_mem hx),mul_inv_cancel,mul_inv_cancel,one]

def symm : Fit D e d A B where
  f := F.f.symm
  base x := by rw [← F.base,F.f.apply_symm_apply]
  fix x hx := by
    apply F.f.injective
    rw [F.f.apply_symm_apply,F.fix _ (by rwa [cl_π])]; rfl
  mul x y hx hy := by
    apply F.f.injective
    rw [F.f.apply_symm_apply,F.mul _ _ (by rwa [← F.base,F.f.apply_symm_apply])
      (by rwa [← F.base,F.f.apply_symm_apply]),F.f.apply_symm_apply,F.f.apply_symm_apply]
  norm T U h y := by
    have H := F.norm U T (fun x => by rw [h,F.f.symm_apply_apply]) (F.f.symm y)
    rw [F.f.apply_symm_apply] at H
    exact H.symm

def transport (U : slice D d A B) : slice D e A B := by
  let T : Subgroup (D.G e) :=
    { carrier := F.f '' (U.val : Set (D.G d))
      one_mem' := ⟨1,U.val.one_mem,F.one⟩
      mul_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
        exact ⟨x*y,U.val.mul_mem hx hy,F.mul _ _ (inA U hx) (inA U hy)⟩
      inv_mem' := by
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨x⁻¹,U.val.inv_mem hx,F.inv _ (inA U hx)⟩ }
  refine ⟨T,?_,?_⟩
  · rw [← U.property.1]
    ext x
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
      exact ⟨y,hy,(F.base y).symm.trans h⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨F.f y,⟨y,hy,rfl⟩,F.base y⟩
  · rw [← U.property.2]
    ext z
    change cen D e z ∈ F.f '' (U.val : Set (D.G d)) ↔ cen D d z ∈ U.val
    rw [← F.center]
    exact ⟨by rintro ⟨y,hy,h⟩; exact F.f.injective h ▸ hy,fun h => ⟨_,h,rfl⟩⟩

theorem mem_t (U : slice D d A B) (x : D.G d) : x ∈ U.val ↔ F.f x ∈ (F.transport U).val :=
  ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨y,hy,h⟩; exact F.f.injective h ▸ hy⟩

def transfer : slice D d A B ≃ slice D e A B where
  toFun := F.transport
  invFun := F.symm.transport
  left_inv U := by
    apply Subtype.ext; apply Subgroup.ext
    intro x
    exact ((F.mem_t U x).trans ((F.symm.mem_t _ (F.f x)).trans (by
      change F.f.symm (F.f x) ∈ _ ↔ _
      rw [F.f.symm_apply_apply]))).symm
  right_inv T := by
    apply Subtype.ext; apply Subgroup.ext
    intro x
    exact ((F.symm.mem_t T x).trans ((F.mem_t _ (F.f.symm x)).trans (by
      rw [F.f.apply_symm_apply]))).symm

end Fit
def Similar {H J : Type} [Group H] [Group J] (U : Subgroup H) (T : Subgroup J) : Prop :=
  Nonempty (U ≃* T) ∧ (U = ⊥ ↔ T = ⊥) ∧ (U = Subgroup.center H ↔ T = Subgroup.center J) ∧
    (U = frattini H ↔ T = frattini J)

theorem Fit.similar (F : Fit D d e A B) (U : slice D d A B) :
    Similar U.val (F.transfer U).val ∧
    Nat.card (Subgroup.normalizer (U.val : Set (D.G d))) =
      Nat.card (Subgroup.normalizer ((F.transfer U).val : Set (D.G e))) := by
  let T := F.transfer U
  have H (x : D.G d) : x ∈ U.val ↔ F.f x ∈ T.val := F.mem_t U x
  have He (P : Subgroup (D.G d)) (Q : Subgroup (D.G e))
      (h : ∀ x, x ∈ P ↔ F.f x ∈ Q) : U.val = P ↔ T.val = Q := by
    rw [SetLike.ext_iff,SetLike.ext_iff,F.f.surjective.forall]
    exact forall_congr' fun x => iff_congr (H x) (h x)
  refine ⟨⟨⟨{ toEquiv := F.f.subtypeEquiv H
              map_mul' := fun x y => Subtype.ext (F.mul _ _ (inA U x.property) (inA U y.property)) }⟩,
      He _ _ ?_,He _ _ ?_,He _ _ ?_⟩,
    Nat.card_congr (F.f.subtypeEquiv (F.norm U T H))⟩
  · intro x
    simp only [Subgroup.mem_bot]
    exact (F.f.injective.eq_iff' F.one).symm
  · intro x
    rw [central_iff,central_iff]
    constructor
    · intro h; rw [F.fix x (by simp [π,h]),cl_v,h]
    intro h
    rw [F.fix x (by rw [← F.base]; simp [π,h]),cl_v] at h
    exact h
  · intro x
    rw [frat_iff,frat_iff,F.base]

