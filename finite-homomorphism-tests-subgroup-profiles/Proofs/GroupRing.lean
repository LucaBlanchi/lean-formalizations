module

public import Proofs.Actions
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Module.End

@[expose] public noncomputable section

namespace TwoProfiles.Tests

/-- An idempotent is precisely a projection onto a direct summand. -/
def Indecomposable (R M : Type) [Ring R] [AddCommGroup M] [Module R M] :=
  Nontrivial M ∧ ∀ f : M →ₗ[R] M, (∀ x, f (f x) = f x) →
    (∀ x, f x = 0) ∨ ∀ x, f x = x

def FiniteRepType (R : Type) [Ring R] :=
  ∃ (I : Type) (_ : Fintype I) (M : I → Type) (_ : ∀ i, AddCommGroup (M i))
    (_ : ∀ i, Module R (M i)) (_ : ∀ i, Finite (M i)),
    (∀ i, Indecomposable R (M i)) ∧ ∀ N : Type, ∀ [AddCommGroup N] [Module R N] [Finite N],
      Indecomposable R N → ∃ i, Nonempty (N ≃ₗ[R] M i)

namespace RingAction

abbrev R (Q : Type) (m : ℕ) := MonoidAlgebra (ZMod m) Q

variable (Q : Type) [Group Q] (m : ℕ) (M : Type) [AddCommGroup M] [Module (R Q m) M]
open MonoidAlgebra

def action [Finite M] : Act Q :=
  Act.create (Multiplicative M) (fun q x =>
    Multiplicative.ofAdd (of (ZMod m) Q q • x.toAdd))
    (fun x => by rw [map_one,one_smul]; rfl)
    (fun q r x => by rw [map_mul,mul_smul]; rfl)
    (fun q x y => congrArg Multiplicative.ofAdd (smul_add (of (ZMod m) Q q) x.toAdd y.toAdd))

theorem killed [Finite M] : (action Q m M).Killed m := by
  intro x
  have e : (m : R Q m) = 0 := by
    rw [← map_natCast (singleOneRingHom (M := Q) (R := ZMod m)),ZMod.natCast_self,map_zero]
  let y : M := x
  change m • y = 0
  rw [← Nat.cast_smul_eq_nsmul (R Q m),e,zero_smul]

variable {Q m M} {N : Type} [AddCommGroup N] [Module (R Q m) N]

lemma linear (f : M →+ N)
    (h : ∀ q : Q, ∀ x : M, f (of (ZMod m) Q q • x) = of (ZMod m) Q q • f x)
    (r : R Q m) (x : M) : f (r • x) = r • f x := by
  induction r using MonoidAlgebra.induction_on with
  | of q => exact h q x
  | add y z hy hz => rw [add_smul,add_smul,map_add,hy,hz]
  | smul a y hy =>
    rw [← ZMod.intCast_zmod_cast a,Int.cast_smul_eq_zsmul,smul_assoc,smul_assoc,
      map_zsmul,hy]

variable [Finite M] [Finite N]

lemma indec (h : Indecomposable (R Q m) M) : (action Q m M).Indec := by
  refine ⟨h.1,fun f hf hp => ?_⟩
  let g : M →+ M := AddMonoidHom.toMultiplicative.symm f
  let l : M →ₗ[R Q m] M := { g with map_smul' := linear g (fun q x => hf q x) }
  exact h.2 l hp

def equiv {e : (action Q m M) ≃* (action Q m N)}
    (h : (action Q m M).Respects (action Q m N) e) : M ≃ₗ[R Q m] N :=
  let g : M ≃+ N := AddEquiv.toMultiplicative.symm e
  { g with map_smul' := linear g.toAddMonoidHom (fun q x => h q x) }

variable (A : Act Q) (h : A.Killed m)

def rep [Module (ZMod m) (Additive A)] : Q →* Module.End (ZMod m) (Additive A) where
  toFun q := (MonoidHom.toAdditive (A.ρ q).toMonoidHom).toZModLinearMap m
  map_mul' p q := LinearMap.ext fun x => A.mul_apply p q x.toMul
  map_one' := LinearMap.ext fun x => A.one_apply x.toMul

@[instance_reducible] def ringModule (h : A.Killed m) : Module (R Q m) (Additive A) :=
  let _ := AddCommGroup.zmodModule (G := Additive A) (n := m) (fun x => h x.toMul)
  Module.compHom (Additive A) (lift (ZMod m) (Module.End (ZMod m) (Additive A)) Q (rep A)).toRingHom

lemma ring_indec (h : A.Killed m) (hi : A.Indec) :
    let _ := ringModule A h
    Indecomposable (R Q m) (Additive A) := by
  let _ := ringModule A h
  have e (q) (x : Additive A) :
      of (ZMod m) Q q • x = Additive.ofMul (A.ρ q x.toMul) := by
    let _ := AddCommGroup.zmodModule (G := Additive A) (n := m) (fun x => h x.toMul)
    change (lift (ZMod m) (Module.End (ZMod m) (Additive A)) Q
      (rep A) (of (ZMod m) Q q)) x = _
    rw [lift_of]
    rfl
  refine ⟨hi.1,fun f hf => ?_⟩
  let g : A →* A := MonoidHom.toAdditive.symm f.toAddMonoidHom
  have hg : A.Respects A g := by
    intro q x
    have eq := f.map_smul (of (ZMod m) Q q) (Additive.ofMul x)
    rw [e,e] at eq
    exact eq
  exact hi.2 g hg hf

end RingAction
end TwoProfiles.Tests
