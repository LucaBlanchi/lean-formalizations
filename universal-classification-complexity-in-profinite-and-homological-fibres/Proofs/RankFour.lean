module

public import Proofs.Projective
public import Proofs.Present
public import Proofs.FreeFinite
public import Proofs.FreeBase
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace ProfiniteFibres

abbrev Plane := Lattice (Fin 2)
abbrev RankFour := Plane × Plane
abbrev Z := Multiplicative ℤ

def plane_equiv : Plane ≃* Z × Z where
  toFun x := (.ofAdd (x.toAdd 0),.ofAdd (x.toAdd 1))
  invFun x := .ofAdd (fun i => if i = 0 then x.1.toAdd else x.2.toAdd)
  left_inv := by
    intro x; apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> rfl
  right_inv := by intro x; rfl
  map_mul' := by intro x y; rfl

lemma fp_prod {G H : Type} [Group G] [Group H]
    [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H] :
    Group.IsFinitelyPresented (G × H) := by
  have := finite_extension (1 : H →* MulAut G)
  exact Group.IsFinitelyPresented.equiv SemidirectProduct.mulEquivProd

lemma fp_four : Group.IsFinitelyPresented RankFour := by
  have : Group.IsFinitelyPresented (Z × Z) := fp_prod
  have := Group.IsFinitelyPresented.equiv plane_equiv.symm
  exact fp_prod

lemma residual_four : Group.ResiduallyFinite RankFour := by
  have := residual_free Unit
  let e : Z ≃* FreeGroup Unit := FreeGroup.mulEquivIntOfUnique.symm
  have := residual_inj e.toMonoidHom e.injective
  have := residual_inj plane_equiv.toMonoidHom plane_equiv.injective
  infer_instance

def NoTorsion (G : Type) [Group G] := ∀ (x : G) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1

lemma no_torsion {G H : Type} [CommGroup G] [Group H] [IsMulTorsionFree G]
    (h : NoTorsion H) (α : H →* MulAut G) :
    NoTorsion (SemidirectProduct G H α) := by
  intro x n hn he
  have hh : x.right = 1 :=
    h x.right n hn (by
      change SemidirectProduct.rightHom x ^ n = _
      rw [← map_pow,he,map_one])
  rw [fibre_identity (x:=x) hh] at he ⊢
  rw [← map_pow] at he
  have hx : x.left = 1 := pow_left_injective hn
    ((SemidirectProduct.inl_injective (φ:=α) (he.trans (map_one _).symm)).trans
      (one_pow n).symm)
  rw [hx,map_one]

lemma free_no_torsion (ι : Type) : NoTorsion (Double (FreeGroup ι)) := by
  intro x n hn he
  apply (free_equiv ι).injective
  apply pow_left_injective hn
  dsimp only
  rw [← map_pow,he,map_one,one_pow]

lemma free_infinite (ι : Type) [Nonempty ι] : Infinite (FreeGroup ι) := by
  let i := Classical.arbitrary ι
  let f := FreeGroup.lift (fun _ : ι => Multiplicative.ofAdd (1:ℤ))
  apply Infinite.of_injective (fun n : ℕ => FreeGroup.of i ^ n)
  intro n m h
  have hh := congrArg (fun x => (f x).toAdd) h
  simpa [f] using hh

end ProfiniteFibres
