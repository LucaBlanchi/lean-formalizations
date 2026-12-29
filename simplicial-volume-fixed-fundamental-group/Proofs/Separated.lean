module

public import Proofs.Closed

@[expose] public section

namespace DenseSpectrum

open SemidirectProduct

theorem edge_closed (g : Base) (hg : g ∉ edge) :
    ∃ (L : Type) (_ : Group L) (_ : Finite L) (p : Base →* L), ∀ a ∈ edge, p g ≠ p a := by
  by_cases hr : g.right = 1
  · have hl : g.left ∉ reflected := fun h => hg ⟨_,h,SemidirectProduct.ext rfl hr.symm⟩
    obtain ⟨L,lg,lf,p,K,kg,kf,q,hq,hn⟩ := periodic_edge _ hl
    obtain ⟨T,tg,tf,φ,hφ⟩ := finite_shift p q hq
    refine ⟨T,tg,tf,φ,?_⟩
    rintro a ⟨b,hb,rfl⟩ he
    exact hn b hb (hφ _ _ he)
  · have := cyclic_rf
    obtain ⟨H,hg,hf,p,hp⟩ := finite_test hr
    refine ⟨H,hg,hf,p.comp rightHom,?_⟩
    rintro a ⟨b,_,rfl⟩ he
    exact hp (he.trans (map_one p))

theorem separated_edge : Separates Base X := by
  intro x y he
  let a := Quotient.out x
  let b := Quotient.out y
  have ha : (↑a : X) = x := QuotientGroup.out_eq' x
  have hb : (↑b : X) = y := QuotientGroup.out_eq' y
  have hn : b⁻¹*a ∉ edge := by rwa [← QuotientGroup.eq,ha,hb,eq_comm]
  obtain ⟨H,hg,hf,p,hp⟩ := edge_closed _ hn
  refine ⟨H,hg,hf,p,?_⟩
  intro g h e
  have hm : b⁻¹*(g*a) ∈ edge := by
    apply QuotientGroup.eq.mp
    change (↑b : X) = g • (↑a : X)
    rw [hb,ha,e]
  exact hp _ hm (by rw [map_mul,map_mul p _ (g*a),map_mul,h,one_mul])

theorem double_residual : Group.ResiduallyFinite D := by
  have := cyclic_rf
  have : Group.ResiduallyFinite Base := shift_residual (separates_regular Z)
  have : Group.ResiduallyFinite Ambient := shift_residual separated_edge
  infer_instance

theorem wreath_residual : Group.ResiduallyFinite Wreath := by
  have := cyclic_rf
  have := double_residual
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0,0} ?_
  intro g hg
  by_cases hr : g.right = 1
  · have hl : g.left ≠ 1 := fun e => hg (SemidirectProduct.ext e hr)
    obtain ⟨i,hi⟩ : ∃ i : Slot, g.left i ≠ 1 := by
      by_contra! h
      exact hl (funext h)
    obtain ⟨K,kg,kf,q,hq⟩ := finite_test hi
    let p : Z →* Multiplicative Slot :=
      { toFun := fun x => Multiplicative.ofAdd (x.toAdd : Slot)
        map_one' := by simp
        map_mul' := fun a b => by apply Multiplicative.toAdd.injective; simp }
    let τ : (Slot → D) →* K := q.comp (Pi.evalMonoidHom _ i)
    have hτ (z) (hz : p z = 1) (f : Slot → D) : τ (rotate z f) = τ f := by
      have hh : (z.toAdd : Slot) = 0 := congrArg Multiplicative.toAdd hz
      change q (f (i + z.toAdd)) = q (f i)
      rw [hh,add_zero]
    obtain ⟨L,lg,lf,φ,hφ⟩ := finite_extension (ρ := rotate) p τ hτ
    refine ⟨L,lg,lf,φ,fun e => hq ?_⟩
    exact (hφ _ 1 (e.trans (map_one φ).symm)).trans (map_one τ)
  · exact finite_right _ hr

theorem residual : Group.ResiduallyFinite compressed := by
  have := wreath_residual
  infer_instance

end DenseSpectrum
