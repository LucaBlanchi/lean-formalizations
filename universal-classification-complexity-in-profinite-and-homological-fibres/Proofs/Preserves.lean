module

public import Proofs.Bavard
public import Proofs.BoundedDiagrams
public import Proofs.CrossFactors

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical
open CategoryTheory Bounded
variable {G H I D P A : Type} [Group G] [Group H] [Group D] [Group P] [CommGroup A]


open SemidirectProduct

variable {α β : P →* MulAut A} {U : Subgroup (Ext α)} {V : Subgroup (Ext β)}
  [U.FiniteIndex] [V.FiniteIndex]

lemma expands (h : ∃ v, ∀ a, α v a = a^2) :
    ∃ x ∈ U, ∃ n : ℕ, 1 < n ∧ ∀ g : Ext α, g.right = 1 → x*g = g^n*x := by
  obtain ⟨v,hv⟩ := h
  let n := scale U
  let z : Ext α := inr v ^ n
  have hz : z ∈ U := U.normalCore_le (U.normalCore.pow_index_mem _)
  refine ⟨z,hz,2^n,one_lt_pow₀ (by decide) (scale_ne U),?_⟩
  intro g hg
  rw [fibre_identity hg,← map_pow,← mul_inv_eq_iff_eq_mul,conjugate_inl]
  have he : z.right = v^n := by change rightHom z = _; unfold z; rw [map_pow,rightHom_inr]
  rw [he,map_pow,pow_apply hv]

def bijection (α β : P →* MulAut A) (b : P ≃* P) : Ext α ≃ Ext β :=
  ⟨change α β b,change β α b.symm,by intro g; simp [change],by intro g; simp [change]⟩

lemma triple_mem {G : Type} [Group G] {U : Subgroup G} {a x y : G} (ha : a ∈ U)
    (hx : x ∈ U) (hy : y ∈ U) : triple a x y ∈ U :=
  U.mul_mem (U.mul_mem (U.mul_mem ha (U.mul_mem (U.inv_mem hx) hy)) (U.inv_mem ha))
    (U.inv_mem (U.mul_mem (U.inv_mem hx) hy))

theorem preserves (hα : ∃ v, ∀ a, α v a = a^2) (hβ : ∃ v, ∀ a, β v a = a^2)
    (b : P ≃* P) (h : ∀ g, g ∈ U ↔ change α β b g ∈ V) :
    Preserves U V (bijection α β b) := by
  let e := bijection α β b
  have hm : ∀ g, g ∈ U ↔ e g ∈ V := h
  have ht (f : Ext β → ℝ) (c : ℝ) : Homogeneous V f c ↔ Homogeneous U (f ∘ e) c := by
    constructor
    · intro hf
      exact hf.transfer (p:=rightHom) (expands hβ) e (fun x => (hm x).mp)
        (b.toMonoidHom.comp rightHom) (fun _ => rfl)
    intro hf
    have hh := hf.transfer (p:=rightHom) (expands hα) e.symm
      (fun x hx => (hm _).mpr (by simpa)) (b.symm.toMonoidHom.comp rightHom) (fun _ => rfl)
    simpa [Function.comp_def] using hh
  refine ⟨h,ht,?_,?_⟩
  · intro T _ x s _
    have hv := transfer_values e ht x s
    exact ⟨hv,by rw [Null,Null,hv],by rw [scl,scl,hv]⟩
  intro a ha x hx y hy
  rw [scl,scl,transfer_values e ht]
  have hh {f : Ext β → ℝ} (hf : Homogeneous V f 1) :
      f (e (triple a x y)) = f (triple (e a) (e x) (e y)) := by
    apply hf.flat (p:=rightHom) (expands hβ) _ _ ((hm _).mp (triple_mem ha hx hy))
      (triple_mem ((hm _).mp ha) ((hm _).mp hx) ((hm _).mp hy))
    simp [triple,e,bijection,change]
  congr 2
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩; exact ⟨f,hf,by simp [hh hf]; rfl⟩
  rintro ⟨f,hf,rfl⟩; exact ⟨f,hf,by simp [hh hf]; rfl⟩

end ProfiniteFibres.Dilation
