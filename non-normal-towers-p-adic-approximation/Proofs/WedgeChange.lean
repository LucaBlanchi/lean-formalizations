module

public import Proofs.Coefficient

/-! Simultaneous coefficient change on all factors of the wedge. -/
@[expose] public noncomputable section
attribute [local instance] NonNormalTower.productTopology

namespace NonNormalTower

open Classical Module Mapping
open scoped nonZeroDivisors

variable {ι : Type} [Fintype ι] {A B : ι → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]

def blocks (f : ∀ i, A i →ₗ[ℤ] B i) : (∀ i, A i) →ₗ[ℤ] (∀ i, B i) where
  toFun x i := f i (x i)
  map_add' _ _ := funext fun i => map_add (f i) _ _
  map_smul' k _ := funext fun i => map_zsmul (f i) k _

lemma blocks_local (S : Submonoid ℤ) (f : ∀ i, A i →ₗ[ℤ] B i)
    (loc : ∀ i, IsLocalizedModule S (f i)) :
    IsLocalizedModule S (blocks f) := by
  constructor
  · intro s
    apply (Module.End.isUnit_iff _).mpr
    have bij (i : ι) := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (f i) s)
    constructor
    · exact fun _ _ he => funext fun i => (bij i).1 (congrFun he i)
    · intro y
      choose x hx using fun i => (bij i).2 (y i)
      exact ⟨x,funext hx⟩
  · intro y
    choose z hz using fun i => IsLocalizedModule.surj S (f i) (y i)
    let s := ∏ i, (z i).2
    choose t ht using fun i => show (z i).2 ∣ s from Finset.dvd_prod_of_mem
      (fun j => (z j).2) (Finset.mem_univ _)
    refine ⟨(fun i => (t i).val • (z i).1,s),?_⟩
    funext i
    change s.val • y i = f i ((t i).val • (z i).1)
    have h : (z i).2.val • y i = f i (z i).1 := hz i
    rw [ht i,Submonoid.coe_mul,mul_comm,mul_smul,h,map_zsmul]
  · intro x y he
    choose r hr using fun i => IsLocalizedModule.exists_of_eq (S:=S) (f:=f i)
      (show f i (x i) = f i (y i) from congrFun he i)
    refine ⟨∏ i, r i,?_⟩
    funext i
    obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    rw [ht,mul_comm,mul_smul,mul_smul]
    exact congrArg (fun z : A i => t • z) (hr i)

abbrev HtwoR (R : Type) [CommRing R] (p : ℕ) (H : Subgroup (G p)) :=
  ∀ i : Roles p,
    let K := H.comap (embedding p (GroupAt p))
    cellCoeff R (A := magnitude p i) (actionAt K i)

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (G p)}

def changeCoeff (R : Type) [CommRing R] (p : ℕ) (H : Subgroup (G p)) :
    Htwo p H →ₗ[ℤ] HtwoR R p H :=
  blocks fun i => scalarMap R (A := magnitude p i)
    (actionAt (H.comap (embedding p (GroupAt p))) i)

lemma change_local (R : Type) [CommRing R] (S : Submonoid ℤ) [IsLocalization S R]
    (reg : S ≤ (ℤ)⁰) (ho : Open H) :
    IsLocalizedModule S (changeCoeff R p H) := by
  have := open_index (pulls ho)
  apply blocks_local
  intro i
  exact cell_local R _ S reg

theorem rational_change (ho : Open H) :
    finrank ℚ (HtwoR ℚ p H) = b p H := by
  have := change_local ℚ (ℤ)⁰ le_rfl ho
  rw [IsLocalization.finrank_eq ℚ (ℤ)⁰ le_rfl]
  exact IsLocalizedModule.finrank_eq (ℤ)⁰ (changeCoeff ℚ p H) le_rfl

end NonNormalTower
