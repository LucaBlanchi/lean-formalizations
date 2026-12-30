module

public import Proofs.RetractBase
public import Proofs.ScaledPrint

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

open Monoid SemidirectProduct FreeBase
variable {Y K : Type} [Group K] (δ : Torus →* MulAut K)

abbrev weight (Y : Type) (δ : Torus →* MulAut K) : Total Y δ →* Torus := rightHom

def kernel_equiv (Y : Type) (δ : Torus →* MulAut K) : BaseK Y K ≃* (weight Y δ).ker := by
  let f : BaseK Y K →* (weight Y δ).ker :=
    SemidirectProduct.inl.codRestrict _ (fun x => rfl)
  apply MulEquiv.ofBijective f
  constructor
  · intro x y he; exact inl_injective (congrArg Subtype.val he)
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := (semidirect_ker x).mp hx
    exact ⟨a,rfl⟩

lemma kernel_independent [Nonempty Y] : Independent (weight Y δ).ker :=
  independent_of_equiv (kernel_equiv Y δ).symm independent_K

lemma kernel_radical [Nonempty Y] : TrivialRadical (weight Y δ).ker := by
  intro U _ x _ h
  exact or_self_iff.mp (kernel_independent δ U x x h)

lemma rank_two_fp : Group.IsFinitelyPresented Torus := fp_prod

lemma rank_two_rf : Group.ResiduallyFinite Torus := by
  have := residual_free Unit
  let e : Z ≃* FreeGroup Unit := FreeGroup.mulEquivIntOfUnique.symm
  have := residual_inj e.toMonoidHom e.injective
  infer_instance

lemma torsion_total (Y : Type) (h : NoTorsion K) : NoTorsion (Total Y δ) :=
  no_torsion_semidirect (torsion_K h)
    (fun _ _ hn he => pow_left_injective hn (he.trans (one_pow _).symm)) _

variable [Finite Y] [Group.IsFinitelyPresented K]

lemma kernel_fg : Group.FG (weight Y δ).ker := by
  have := generated (BaseK Y K)
  exact IsMulFG.of_surjective (kernel_equiv Y δ).toMonoidHom (kernel_equiv Y δ).surjective

lemma total_fp : Group.IsFinitelyPresented (Total Y δ) := by
  have := rank_two_fp
  exact finite_extension _

lemma total_rf [Group.ResiduallyFinite K] : Group.ResiduallyFinite (Total Y δ) := by
  have := rank_two_rf
  have : Group.ResiduallyFinite (BaseK Y K) := rf_K
  have := generated (BaseK Y K)
  exact residual_base _

end ProfiniteFibres.Dilation
