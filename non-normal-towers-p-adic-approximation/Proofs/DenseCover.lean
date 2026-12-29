module

public import Proofs.CellularTest

/-! Push the incidence matrices along the dense structure homomorphism
Γ → E. The resulting cellular cohomology on E/H is isomorphic to that
on Γ/φ⁻¹(H). -/
@[expose] public noncomputable section

namespace NonNormalTower.Cells

open Classical Module

variable {Γ E I J K X Y R : Type} [Group Γ] [Group E] [CommRing R] (φ : Γ →* E)

def pushRows (D : Rows Γ I J) : Rows E I J :=
  fun j => (D j).map fun (i,g,z) => (i,φ g,z)

lemma cob_pull (α : Motion Γ X) (β : Motion E Y) (D : Rows Γ I J) (f : X → Y)
    (act : ∀ g x, f (α g x) = β (φ g) (f x)) (v : Y → I → R) :
    cob R α D (v ∘ f) = (cob R β (pushRows φ D) v) ∘ f := by
  funext x j
  change sumRow R α (D j) x (v ∘ f) = sumRow R β (pushRows φ D j) (f x) v
  unfold sumRow pushRows
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,g,z⟩ _
  change z • v (f (α g x)) i = z • v (β (φ g) (f x)) i
  rw [act]

def Window.push (W : Window Γ R I J K) : Window E R I J K where
  lower := pushRows φ W.lower
  upper := pushRows φ W.upper
  chain v := by
    funext y
    let f := fun g => φ g * y
    have act (g x) : f (regular Γ g x) = regular E (φ g) (f x) := by
      change φ (g*x)*y = φ g * (φ x*y)
      rw [map_mul,mul_assoc]
    have h := W.chain (v ∘ f)
    rw [cob_pull φ _ _ _ f act,cob_pull φ _ _ _ f act] at h
    have he := congrFun h 1
    rw [Function.comp_apply,show f 1 = y from by simp [f]] at he
    exact he

variable [TopologicalSpace E] [IsTopologicalGroup E] {H : Subgroup E}
  (dense : DenseRange φ) (ho : Open H)

def sheets (dense : DenseRange φ) (ho : Open H) :
    Respects (cosets (H.comap φ)) ((cosets H).comp φ) := by
  let f : Γ ⧸ H.comap φ → E ⧸ H := Quotient.lift (fun g => ↑(φ g)) (by
    intro g h he
    rw [QuotientGroup.eq,←map_inv,←map_mul]
    exact (QuotientGroup.eq (s:=H.comap φ)).mp (Quotient.sound he))
  have hi : Function.Injective f := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | _ g =>
      induction y using QuotientGroup.induction_on with
      | _ h =>
        change (↑(φ g) : E ⧸ H) = ↑(φ h) → _
        rw [QuotientGroup.eq,←map_inv,←map_mul,QuotientGroup.eq]
        exact id
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g,hg⟩ := dense.exists_mem_open
      (show IsOpen ((fun z => x⁻¹*z) ⁻¹' (H : Set E)) from ho.preimage (continuous_const.mul continuous_id))
      ⟨x,show x⁻¹*x ∈ H from by simp⟩
    exact ⟨↑g,((QuotientGroup.eq (s:=H)).mpr hg).symm⟩
  refine ⟨Equiv.ofBijective f ⟨hi,hs⟩,?_⟩
  intro g x
  induction x using QuotientGroup.induction_on with
  | _ k => change (↑(φ (g*k)) : E ⧸ H) = ↑(φ g*φ k);rw [map_mul]

def sheetPull (dense : DenseRange φ) (ho : Open H) (I R : Type) [CommRing R] :
    ((E ⧸ H) → I → R) ≃ₗ[R] ((Γ ⧸ H.comap φ) → I → R) where
  toFun x := x ∘ (sheets φ dense ho).e
  invFun x := x ∘ (sheets φ dense ho).e.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cob_commute (dense : DenseRange φ) (ho : Open H) (D : Rows Γ I J) (x : E ⧸ H → I → R) :
    cob R (cosets (H.comap φ)) D (sheetPull φ dense ho I R x) =
      sheetPull φ dense ho J R (cob R (cosets H) (pushRows φ D) x) :=
  cob_pull φ _ _ _ _ (sheets φ dense ho).apply x

end NonNormalTower.Cells
