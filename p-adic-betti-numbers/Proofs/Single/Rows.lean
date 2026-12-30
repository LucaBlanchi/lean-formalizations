module

public import Proofs.Single.Tests

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I D T : Type} [Group Q] [Field K] [Fintype Q] [Group D]

variable (P : Panel Q X I) (ρ : T → D) (keep : I → Prop) (f : D × Q → K)

variable (S : Set (Expr X T))

abbrev Axis (P : Panel Q X I) (K : Type) [Field K] := Fin (finrank K (P.Cell K))
def basis (P : Panel Q X I) (K : Type) [Field K] :
    P.Cell K ≃ₗ[K] (Axis P K → K) := (finBasis K (P.Cell K)).equivFun

def vector {V : Type} [AddCommGroup V] (g : X → D → V) : Expr X T → D → V
  | .atom x,d => g x d
  | .zero,_ => 0
  | .sub a b,d => vector g a d - vector g b d
  | .shift t a,d => vector g a (d*ρ t)

theorem vec {V : Type} [AddCommGroup V] [Module K V] (g : X → D → V)
    (L : V →ₗ[K] K) (e : Expr X T) (d : D) :
    Expr.eval (Expr.trans K ρ) (fun x z => L (g x z)) e d = L (vector ρ g e d) := by
  induction e generalizing d with
  | atom x => rfl
  | zero => simp [Expr.eval,vector]
  | sub a b ha hb => rw [Expr.eval,vector,Pi.sub_apply,ha,hb,map_sub]
  | shift t a ih => exact ih _

theorem coordinates (g : X → D → P.Cell K) :
    (∀ q, (fun x d => (g x d).val q) ∈ Expr.sol S (Expr.trans K ρ)) ↔
      (∀ j, (fun x d => basis P K (g x d) j) ∈ Expr.sol S (Expr.trans K ρ)) := by
  constructor
  · intro h j e he
    ext d
    let L := (LinearMap.proj j).comp (basis P K).toLinearMap
    have hz : vector ρ g e d = 0 := by
      apply Subtype.ext
      funext q
      let F := (LinearMap.proj q).comp (P.Cell K).subtype
      exact (vec ρ g F e d).symm.trans (congrFun (h q e he) d)
    exact (vec ρ g L e d).trans (by rw [hz,map_zero]; rfl)
  intro h q e he
  ext d
  let L := (LinearMap.proj q).comp (P.Cell K).subtype
  have hz : vector ρ g e d = 0 := by
    apply (basis P K).injective
    rw [map_zero]
    funext j
    let F := (LinearMap.proj j).comp (basis P K).toLinearMap
    exact (vec ρ g F e d).symm.trans (congrFun (h j e he) d)
  exact (vec ρ g L e d).trans (by rw [hz,map_zero]; rfl)

def bits (P : Panel Q X I) (K : Type) [Field K] (keep : I → Prop) (i : Option I) :
    Submodule K (Q → K) := if survives keep i then P.Bit K i else ⊥

theorem bits_in (i : Option I) (u : bits P K keep i) : u.val ∈ P.Bit K i := by
  have h := u.property
  unfold bits at h
  split at h
  · exact h
  have hz : u.val = 0 := h; rw [hz]; exact Submodule.zero_mem _

abbrev Data (P : Panel Q X I) (K : Type) [Field K] (ρ : T → D) (keep : I → Prop)
    (S : Set (Expr X T)) :=
  (Axis P K → Expr.sol S (Expr.trans K ρ)) × ((i : Option I) → bits P K keep i)

def inputs (v : Data P K ρ keep S) (x : X) (d : D) : P.Cell K :=
  (basis P K).symm (fun j => (v.1 j).val x d)

end PadicBetti.Single
