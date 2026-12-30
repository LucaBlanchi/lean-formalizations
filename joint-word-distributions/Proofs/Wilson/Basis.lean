module
public import Proofs.Wilson.Plane
public import Mathlib.FieldTheory.PrimitiveElement
@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {F K : Type} [Field F] [Field K] [Algebra F K] {L : Dual F K} {a b : K}

variable [FiniteDimensional F K]

theorem power_basis (hp : (finrank F K).Prime) (ha : Outside F a) :
    ∃ B : Basis (Fin (finrank F K)) F K, ∀ i, B i = a^i.val := by
  let := IntermediateField.isSimpleOrder_of_finrank_prime F K hp
  have full : IntermediateField.adjoin F {a} = ⊤ := by
    refine (eq_bot_or_eq_top _).resolve_left ?_
    intro h
    have mem := IntermediateField.mem_adjoin_simple_self F a
    rw [h,IntermediateField.mem_bot] at mem
    obtain ⟨c,hc⟩ := mem
    exact ha c hc
  have e := (Field.primitive_element_iff_minpoly_natDegree_eq F a).mp full
  have hi : LinearIndependent F (fun i : Fin (finrank F K) => a ^ i.val) := by
    rw [← e]
    exact linearIndependent_pow a
  let := NeZero.of_pos hp.pos
  exact ⟨Basis.mk hi (hi.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)).ge,
    fun i => Basis.mk_apply _ _ i⟩

theorem partial_eq (hp : (finrank F K).Prime) (ha : Outside F a) (hb : Outside F b) :
    ∃ (S : K ≃ₗ[F] K) (l : Dual F K), l ≠ 0 ∧
      ∀ x, l x = 0 → S (a*x) = b * S x := by
  obtain ⟨A,hA⟩ := power_basis hp ha
  obtain ⟨B,hB⟩ := power_basis hp hb
  let S := A.equiv B (Equiv.refl _)
  let t : Fin (finrank F K) := ⟨finrank F K - 1,by have := hp.pos; omega⟩
  refine ⟨S,A.coord t,fun h => ?_,fun x hx => ?_⟩
  · have e := DFunLike.congr_fun h (A t)
    simp at e
  have step (i : Fin (finrank F K)) (h : i ≠ t) : S (a*A i) = b * S (A i) := by
    let j : Fin (finrank F K) := ⟨i.val+1,by
      have hh : i.val ≠ t.val := fun e => h (Fin.ext e)
      simp only [t] at hh
      omega⟩
    rw [show a*A i = A j by rw [hA,hA,pow_succ']]
    simp only [S,Basis.equiv_apply,Equiv.refl_apply,hB,j,pow_succ']
  conv_lhs => rw [← A.sum_repr x,Finset.mul_sum,map_sum]
  conv_rhs => rw [← A.sum_repr x,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i = t
  · subst i
    change A.repr x t = 0 at hx
    simp [hx]
  rw [mul_smul_comm,map_smul,step i e,map_smul,mul_smul_comm]

end WordTests.Wilson
