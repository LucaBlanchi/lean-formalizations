module

public import Proofs.Single.Rows

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I D T : Type} [Group Q] [Field K] [Fintype Q] [Group D]

variable (P : Panel Q X I) (ρ : T → D) (keep : I → Prop) (f : D × Q → K)

variable (S : Set (Expr X T)) [Fintype X] [Fintype I]

def pack (K : Type) [Field K] : Data P K ρ keep S →ₗ[K] (D × Q → K) where
  toFun v z := P.assemble (fun x => (inputs P ρ keep S v x z.1).val) (fun i => (v.2 i).val) z.2
  map_add' v w := by
    funext z
    have h (x : X) : inputs P ρ keep S (v+w) x z.1 =
        inputs P ρ keep S v x z.1 + inputs P ρ keep S w x z.1 := map_add (basis P K).symm _ _
    simp only [Panel.assemble,h,Submodule.coe_add,map_add,sum_add_distrib,
      Prod.snd_add,Pi.add_apply,add_add_add_comm]
  map_smul' c v := by
    funext z
    have h (x : X) : inputs P ρ keep S (c • v) x z.1 =
        c • inputs P ρ keep S v x z.1 := map_smul (basis P K).symm _ _
    simp [Panel.assemble,h,← smul_sum,mul_add]

variable [NeZero (Nat.card Q : K)]

theorem unpack (v : Data P K ρ keep S) (d : D) :
    (∀ x, main P (pack P ρ keep S K v) x d = (inputs P ρ keep S v x d).val) ∧
    (∀ i, side P (pack P ρ keep S K v) i d = (v.2 i).val) :=
  P.extract (fun x => (inputs P ρ keep S v x d).val) (fun i => (v.2 i).val) (fun x => (inputs P ρ keep S v x d).property) (fun i => bits_in P keep i (v.2 i))

theorem inj_pack : Function.Injective (pack P ρ keep S K) := by
  intro v w h
  apply Prod.ext
  · funext j
    apply Subtype.ext
    funext x d
    have hu : inputs P ρ keep S v x d = inputs P ρ keep S w x d := by
      apply Subtype.ext
      rw [← (unpack P ρ keep S v d).1, h, (unpack P ρ keep S w d).1]
    have hc := congrArg (basis P K) hu
    simp only [inputs,LinearEquiv.apply_symm_apply] at hc
    exact congrFun hc j
  funext i
  apply Subtype.ext
  rw [← (unpack P ρ keep S v 1).2, h, (unpack P ρ keep S w 1).2]

end PadicBetti.Single
