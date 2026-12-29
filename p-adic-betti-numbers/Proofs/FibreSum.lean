module

public import Proofs.Presentation
public import Mathlib.GroupTheory.Index

@[expose] public noncomputable section

namespace PadicBetti.Covers.Expr

open Classical Finset

variable {X T V W K : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def readout (S : Set (Expr X T)) (A : T → Module.End K V) (x : X) :
    sol S A →ₗ[K] V where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem map_readout (S : Set (Expr X T)) (A : T → Module.End K V)
    (B : T → Module.End K W) (x : X) (F : V →ₗ[K] W)
    (h : ∀ t v, F (A t v) = B t (F v)) {v : V} (hv : v ∈ LinearMap.range (readout S A x)) :
    F v ∈ LinearMap.range (readout S B x) := by
  obtain ⟨f,rfl⟩ := hv
  have E (e : Expr X T) : eval B (F ∘ f.val) e = F (eval A f.val e) := by
    induction e <;> simp_all [eval]
  refine ⟨⟨F ∘ f.val,?_⟩,rfl⟩
  intro e he
  rw [E,f.property e he,map_zero]

variable {Γ Q : Type} [Group Γ] [Group Q] (π : Γ →* Q)
  (hπ : Function.Surjective π)

def pull (K : Type) [Field K] (π : Γ →* Q) : (Q → K) →ₗ[K] Γ → K where
  toFun f := f ∘ π
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hπ in
theorem pull_rank (S : Submodule K (Q → K)) :
    Module.finrank K (S.map (pull K π)) = Module.finrank K S := by
  have h : Function.Injective (pull K π) := hπ.injective_comp_right
  exact (Submodule.equivMapOfInjective _ h S).finrank_eq.symm

include hπ in
theorem factors (f : Γ → K) (h : ∀ x y, π x = π y → f x = f y) :
    f ∈ LinearMap.range (pull K π) := by
  choose u hu using hπ
  exact ⟨f ∘ u,funext fun x => h _ _ (hu (π x))⟩

variable [Fintype Γ]

def push (K : Type) [Field K] (π : Γ →* Q) (hπ : Function.Surjective π) :
    (Γ → K) →ₗ[K] Q → K where
  toFun f q := (Fintype.card π.ker : K)⁻¹ *
    ∑ k : π.ker, f (k.val * (hπ q).choose)
  map_add' f g := by ext; simp [sum_add_distrib,mul_add]
  map_smul' c f := by ext; simp [← mul_sum,mul_left_comm]

theorem push_spec (f : Γ → K) (x : Γ) :
    push K π hπ f (π x) = (Fintype.card π.ker : K)⁻¹ * ∑ k : π.ker, f (k.val * x) := by
  let a := (hπ (π x)).choose
  let b : π.ker := ⟨a*x⁻¹,by simp [a,MonoidHom.mem_ker,(hπ (π x)).choose_spec]⟩
  change _ * ∑ k : π.ker, f (k.val * a) = _
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight b) (fun k : π.ker => f (k.val*x))]
  simp [b,mul_assoc]

theorem push_shift (F : T → Γ) (t : T) (f : Γ → K) :
    push K π hπ (trans K F t f) = trans K (π ∘ F) t (push K π hπ f) := by
  ext q
  obtain ⟨x,rfl⟩ := hπ q
  change _ = push K π hπ f (π x * π (F t))
  rw [← map_mul,push_spec,push_spec]
  simp [trans,mul_assoc]

theorem push_pull [NeZero (Fintype.card π.ker : K)] (g : Q → K) :
    push K π hπ (pull K π g) = g := by
  ext q
  obtain ⟨x,rfl⟩ := hπ q
  rw [push_spec]
  have H (k : π.ker) : π k.val = 1 := MonoidHom.mem_ker.mp k.property
  simp only [pull,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,map_mul,H,one_mul,
    sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (NeZero.ne (Fintype.card π.ker : K))]

include hπ in
theorem descent [NeZero (Fintype.card π.ker : K)] (S : Set (Expr X T)) (F : T → Γ) (x : X) :
    (LinearMap.range (readout S (trans K (π ∘ F)) x)).map (pull K π) =
      LinearMap.range (readout S (trans K F) x) ⊓ LinearMap.range (pull K π) := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨map_readout S _ _ x (pull K π)
      (by intros; ext; simp [pull,trans]) hg,⟨g,rfl⟩⟩
  · rintro ⟨hf,⟨g,rfl⟩⟩
    have e := map_readout S _ _ x (push K π hπ) (push_shift π hπ F) hf
    rw [push_pull] at e
    exact ⟨g,e,rfl⟩

end PadicBetti.Covers.Expr
