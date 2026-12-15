module

public import Matrices.PrescribedOrbitalRoots
public import Matrices.PrescribedTransfer
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Matrix MeasureTheory
noncomputable section

variable {V W H K : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [MeasurableSpace H] [MeasurableSpace K]

def Realization (p : ℝ[X]) (a : ℕ) (μ : Measure H) (f : V → V) (l : H → V → V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (J : Type) (_ : MeasurableSpace J) (ν : Measure J) (_ : SFinite ν)
    (A : Matrix ι ι ℝ) (L : Central A J) (e : V ≃ₗ[ℝ] (ι → ℝ)) (j : H → J),
    Orbital p a L ν ∧ MeasurePreserving j μ ν ∧
    (∀ v,e (f v) = A *ᵥ e v) ∧ ∀ h v,e (l h v) = L.act (j h) *ᵥ e v

variable {p q : ℝ[X]} {a : ℕ} {μ : Measure H} {ν : Measure K}
    {f : V → V} {g : W → W} {l : H → V → V} {r : K → W → W}

theorem Realization.pull (h : Realization p a μ f l)
    (w : W ≃ₗ[ℝ] V) {j : K → H} (hj : MeasurePreserving j ν μ)
    (he : ∀ x,w (g x) = f (w x))
    (hr : ∀ k x,w (r k x) = l (j k) (w x)) : Realization p a ν g r := by
  obtain ⟨ι,fi,de,J,m,σ,s,A,L,e,i,ho,hi,ha,hb⟩ := h
  refine ⟨ι,fi,de,J,m,σ,s,A,L,w.trans e,i ∘ j,ho,hi.comp hj,?_,?_⟩
  · intro x
    simp only [LinearEquiv.trans_apply,he,ha]
  intro k x
  simp only [LinearEquiv.trans_apply,hr,hb,Function.comp_apply]

theorem Realization.prod [SFinite μ] [SFinite ν] (ha : 0 < a)
    (h : Realization p a μ f l) (h' : Realization q a ν g r) :
    Realization (p*q) a (μ.prod ν) (fun x : V × W => (f x.1,g x.2))
      (fun z x => (l z.1 x.1, r z.2 x.2)) := by
  obtain ⟨ι,fi,de,J,m,σ,s,A,L,e,i,ho,hi,ha1,hb1⟩ := h
  obtain ⟨κ,fk,dk,I,o,τ,t,B,R,d,j,ho',hj,ha2,hb2⟩ := h'
  let u := (e.prodCongr d).trans (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).symm
  refine ⟨ι ⊕ κ,inferInstance,inferInstance,J × I,inferInstance,σ.prod τ,inferInstance,
    _,L.sum R,u,Prod.map i j,Orbital.join ha ho ho',hi.prod hj,?_,?_⟩
  · intro x
    rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
    change Sum.elim (e (f x.1)) (d (g x.2)) = Sum.elim (A *ᵥ e x.1) (B *ᵥ d x.2)
    rw [ha1,ha2]
  intro z x
  simp only [Central.sum,Prod.map_fst,Prod.map_snd,fromBlocks_mulVec,zero_mulVec,
    add_zero,zero_add]
  change Sum.elim (e (l z.1 x.1)) (d (r z.2 x.2)) =
    Sum.elim (L.act (i z.1) *ᵥ e x.1) (R.act (j z.2) *ᵥ d x.2)
  rw [hb1,hb2]

end
end Matrices.Prescribed
