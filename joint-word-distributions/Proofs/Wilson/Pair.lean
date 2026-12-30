module
public import Proofs.Wilson.Plane

@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {F K : Type} [Field F] [Field K] [Algebra F K] {L : Dual F K} {a b : K}

variable [FiniteDimensional F K]

theorem pairing (hl : L ≠ 0) : ∃ D : K ≃ₗ[F] Dual F K, ∀ x y, D y x = L (x*y) := by
  let M : K →ₗ[F] Dual F K := {
    toFun := fun y => L.comp (LinearMap.mulRight F y)
    map_add' := by intro x y;ext t; simp [mul_add]
    map_smul' := by intro c x;ext t; simp }
  have inj : Injective M := by
    intro x y he
    by_contra ne
    obtain ⟨t,ht⟩ := nonzero hl
    let u := t/(x-y)
    have hh : L (u*x) = L (u*y) := DFunLike.congr_fun he u
    have hz : L (u*(x-y)) = 0 := by rw [mul_sub,map_sub,hh,sub_self]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne)] at hz
    exact ht hz
  let e : Dual F K ≃ₗ[F] K := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
  let N := LinearEquiv.ofInjectiveEndo (e.toLinearMap.comp M) (e.injective.comp inj)
  exact ⟨N.trans e.symm,fun x y => DFunLike.congr_fun (e.symm_apply_apply (M y)) x⟩

theorem contra (hl : L ≠ 0) (S : K ≃ₗ[F] K) :
    ∃ T : K ≃ₗ[F] K, ∀ x y, L (S x*T y) = L (x*y) := by
  obtain ⟨D,hd⟩ := pairing hl
  refine ⟨D.trans (S.dualMap.symm.trans D.symm),fun x y => ?_⟩
  rw [← hd,← hd]
  exact DFunLike.congr_fun (show S.dualMap
    (D (D.symm (S.dualMap.symm (D y)))) = D y by rw [D.apply_symm_apply,S.dualMap.apply_symm_apply]) x

theorem rotate (hl : L ≠ 0) (f : Dual F (K × K)) (hf : f ≠ 0) :
    ∃ R : (K × K) ≃ₗ[F] (K × K), (∀ x, L (R x).1 = f x) ∧
      ∀ x y, det (R x) (R y) = det x y := by
  obtain ⟨D,hd⟩ := pairing hl
  obtain ⟨u,hu⟩ := D.surjective (f.comp (LinearMap.inl F K K))
  obtain ⟨v,hv⟩ := D.surjective (f.comp (LinearMap.inr F K K))
  have lhs (x : K × K) : L (x.1*u + x.2*v) = f x := by
    rw [map_add,← hd,← hd,hu,hv,LinearMap.comp_apply,LinearMap.comp_apply,← map_add]
    simp
  have hn : (u,v) ≠ (0 : K × K) := by
    intro h
    obtain ⟨rfl,rfl⟩ : u = 0 ∧ v = 0 := Prod.mk.inj h
    exact hf (LinearMap.ext fun x => by simpa using (lhs x).symm)
  obtain ⟨⟨w,z⟩,he⟩ := det_sur hn 1
  change u*z-v*w = 1 at he
  let R : K × K →ₗ[F] K × K :=
    { toFun := fun x => (x.1*u+x.2*v,x.1*w+x.2*z)
      map_add' := by intros; ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
      map_smul' := by
        intros; ext <;> simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd] <;>
          simp only [Algebra.smul_def] <;> ring }
  have hdR (x y : K × K) : det (R x) (R y) = det x y := by
    calc
      _ = (u*z-v*w)*det x y := by simp [R,det]; ring
      _ = _ := by rw [he,one_mul]
  have hi : Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    intro x hx
    by_contra h
    obtain ⟨y,hy⟩ := det_sur h 1
    have e := hdR x y
    rw [hx,hy] at e
    simp [det] at e
  exact ⟨LinearEquiv.ofInjectiveEndo R hi,lhs,hdR⟩

end WordTests.Wilson
