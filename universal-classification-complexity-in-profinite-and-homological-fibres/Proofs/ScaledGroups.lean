module

public import Proofs.ScaledIndecomposable
public import Proofs.FiniteDiagrams

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

open Monoid SemidirectProduct FreeBase Machine

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {X Y H K : Type} [Group H] [Group K] (δ : Torus →* MulAut K)
  {π : FreeGroup X →* H} {ρ : FreeGroup X → Base Y →* MulAut RankFour}

def Groups {A P D : Type} [CommGroup A] [Group P] [Group D] (E : ℕ → ℕ → Prop)
    (q : P →* D) (α : ℕ → P →* MulAut A) :=
  Printed (fun i => Ext (α i)) ∧
  (∀ i, Group.IsFinitelyPresented (Ext (α i)) ∧ Group.ResiduallyFinite (Ext (α i)) ∧
    NoTorsion (Ext (α i)) ∧ Indecomposable (Ext (α i)) ∧
    (∃ w, ∀ a, α i w a = a^2) ∧
    ∃ s : D →* Ext (α i), ∀ x, q (s x).right = x) ∧
  ∀ i j, Diagrams q (α i) (α j) ∧
    (Nonempty (Ext (α i) ≃* Ext (α j)) ↔ E i j) ∧
    (AbstractComm (Ext (α i)) (Ext (α j)) ↔ E i j)

def Retracts (E : ℕ → ℕ → Prop) :=
  ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (ρ : ℕ → Base Y →* MulAut RankFour)
    (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A)
    (j : RankFour →* A) (d : Torus →* MulAut A),
    Fibre E ρ ∧ Localized j ∧ Scales d ∧
    ∀ (K : Type) [Group K] [Group.IsFinitelyPresented K] [Group.ResiduallyFinite K],
      NoTorsion K → ∀ δ : Torus →* MulAut K,
      ∃ (τ : Torus →* MulAut (BaseK Y K))
        (p : SemidirectProduct (BaseK Y K) Torus τ →* Base Y)
        (q : SemidirectProduct (BaseK Y K) Torus τ →* Delta δ)
        (α : ℕ → SemidirectProduct (BaseK Y K) Torus τ →* MulAut A),
        (∀ z b, τ z (Coprod.inl b) = Coprod.inl b) ∧
        (∀ z k, τ z (Coprod.inr k) = Coprod.inr (δ z k)) ∧
        (∀ x, p x = Coprod.lift (MonoidHom.id _) 1 x.left) ∧
        (∀ x, q x = ⟨Coprod.lift 1 (MonoidHom.id _) x.left,x.right⟩) ∧
        (∀ i g x, α i g (j x) = d g.right (j (ρ i (p g) x))) ∧ Groups E q α

lemma full_retract (v : FreeGroup Y) (x : Total Y δ) :
    retract Y δ (full_twist Y δ v x) = retract Y δ x := by
  apply SemidirectProduct.ext
  case right => rfl
  change forgetB Y K (across_twist Y K v x.left) = forgetB Y K x.left
  induction x.left using Coprod.induction_on with
  | inl a => simp [across_twist,forgetB]
  | inr b => simp [across_twist,forgetB]
  | mul x y hx hy => rw [map_mul,map_mul,map_mul,hx,hy]

variable [Finite Y] [Nonempty Y] [Group.IsFinitelyPresented K]
  [Group.ResiduallyFinite K] [IsMulTorsionFree A]

include h hr in
lemma groups (hk : NoTorsion K) (hm : Mounted π ρ)
    (hs : FiniteRecipe ρ) (w : ℕ → FreeGroup X) (hv : Matrices (fun i => ρ (w i)))
    {E : ℕ → ℕ → Prop} (he : ∀ i j, π (w i) = π (w j) ↔ E i j) :
    Groups E (retract Y δ) (fun i => representation hd r δ (ρ (w i))) := by
  have : Nontrivial A := h.inj.nontrivial
  have : Group.IsFinitelyPresented (Total Y δ) := total_fp _
  have := generated (Total Y δ)
  have : Group.ResiduallyFinite (Total Y δ) := total_rf _
  have : Group.FG (weight Y δ).ker := kernel_fg _
  have := residual h
  have ht (z) : weight Y δ (SemidirectProduct.inr z) = z := rfl
  refine ⟨print h hd hr ht (proj_zero δ Y) _ hv,?_,?_⟩
  · intro i
    exact ⟨finite_presentation h hd hr ht (proj_zero δ Y) _,
      residual_probes (finite_tests h) _,no_torsion (torsion_total δ Y hk) _,
      indecomp h hd hr δ hm hs _,⟨SemidirectProduct.inr first,fun a => by
        rw [pure hd (proj_zero δ _ _)]; exact hd.1 _⟩,SemidirectProduct.inr.comp (sectionK Y δ),retract_section δ⟩
  intro i k
  let a := w i
  let b := w k
  obtain ⟨_,u,V,hV,hq⟩ := agree_with h hd (r:=r) (p:=proj Y δ) (t:=weight Y δ) (retract Y δ)
    (fun v => ⟨full_twist Y δ v,twist_proj δ v,fun _ => rfl,full_retract δ v⟩) hm a b
  let G (x) := Ext (representation hd r δ (ρ x))
  have h₁ : E i k → Nonempty (G a ≃* G b) :=
    fun e => same hd (allows δ Y) hm a b ((he i k).mpr e)
  have h₂ : Nonempty (G a ≃* G b) → AbstractComm (G a) (G b) :=
    fun e => iso_comm e.some
  have h₃ : AbstractComm (G a) (G b) → E i k := fun e =>
    (he i k).mp (compare h hd hr (proj_onto δ Y) (kernel_radical δ) hs hm a b e)
  exact ⟨diagrams_of_agree _ _ _ _ hV hq,⟨h₃ ∘ h₂,h₁⟩,⟨h₃,h₂ ∘ h₁⟩⟩

end ProfiniteFibres.Dilation
