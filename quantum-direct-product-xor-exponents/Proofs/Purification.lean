module

public import Proofs.QuantumComplex
public import Proofs.Mixture
import Mathlib.Tactic.Positivity

/-! Classical mixing of search algorithms is absorbed into a pure circuit. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical
variable {X Y A : Type} {n q : ℕ} {enc : X → Cube A} {R : X → Y → Prop}
    {f : Word X n → ℝ}

theorem Search.purify (h : Search enc R n q f) :
    ∃ (I : Type) (_ : Fintype I) (v : Cube (Fin n × A) → Vec I) (o : I → Word Y n),
    Pure (Fin n × A) I q v ∧ f = success enc R v o := by
  induction h with
  | pure I t ht v hv o => exact ⟨I,inferInstance,v,o,hv.pad ht,rfl⟩
  | random I f _ ih =>
    choose W inst v o hv he using ih
    let a : Vec I := fun _ => Real.sqrt ((Fintype.card I : ℝ)⁻¹)
    have hI : (Fintype.card I : ℝ) ≠ 0 := by positivity
    have e (i) : a i*a i = (Fintype.card I : ℝ)⁻¹ := Real.mul_self_sqrt (by positivity)
    have ha : dot a a = 1 := by simp [dot,e,hI]
    refine ⟨_,inferInstance,_,fun j => o j.1 j.2,bundle_pure a ha v hv,?_⟩
    funext x
    simp only [mix,he,success,Fintype.sum_sigma,bundle,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp [mul_pow,sq (a i),e]

theorem Search.pure_complex :
    Search enc R n q f ↔ ∃ (I : Type) (_ : Fintype I) (v : Cube (Fin n × A) → I → ℂ)
      (o : I → Word Y n),ComplexRun (Fin n × A) I q v ∧ f = complexSuccess enc R v o := by
  constructor
  · intro h
    obtain ⟨I,_,v,o,hv,rfl⟩ := h.purify
    refine ⟨I,inferInstance,_,o,hv.complexify,?_⟩
    funext x
    simp [complexSuccess,success,weight,extendState]
  rintro ⟨I,_,v,o,hv,rfl⟩
  exact search_equiv.mp (.pure I q le_rfl v hv o)

end DirectProduct
