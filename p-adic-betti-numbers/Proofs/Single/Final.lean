module

public import Proofs.Single.Together

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
open Local

theorem conclusion (p : ℕ) [hp : Fact p.Prime] :
    ∃ (A D : Type) (_ : Fintype A) (_ : Group D) (_ : TopologicalSpace D)
      (w : FreeGroup A) (L : Subgroup (Power.Two ℤ_[p])),
      IsOpen (L : Set (Power.Two ℤ_[p])) ∧ Covers.AffineModel p D ∧ Power.ProTarget p (D × L) ∧
      let Γ := PresentedGroup {w}
      Power.Separates Γ ∧ (∀ α : ℤ_[p], Power.InjectiveAcross Γ (D × L) (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧
        Power.InjectiveAcross Γ (D × L) y) := by
  let d := Fintype.card (Variables p)+1
  have hs : 2 ≤ 2*d+1 := by unfold d; omega
  have h : Fintype.card (Variables p) ≤ p^(d+1) :=
    le_trans (by unfold d; omega : Fintype.card (Variables p) ≤ d+1)
      (Nat.lt_pow_self hp.out.one_lt).le
  let j := (Fintype.equivFin (Variables p)).toEmbedding.trans (Fin.castLEEmb h)
  let := (system_finite p).fintype
  obtain ⟨A,t,w,hw⟩ := together hs (check (device j) (system p))
    (fun _ ha => devices p ha j)
  exact ⟨A,Affine.Target p,t,inferInstance,inferInstance,w,sub p (2*d+1),
    open_sub p hs,Covers.model,product_target p hs,hw⟩

end PadicBetti.Single
