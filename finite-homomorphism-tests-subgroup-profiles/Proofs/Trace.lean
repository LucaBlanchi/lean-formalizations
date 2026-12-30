module

public import Proofs.Primary

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Finset Classical

variable {Q : Type} [Group Q] (P : Subgroup Q) {A : Act Q} {p m b : ℕ}

def rep (u : Q ⧸ P) := Quotient.out u

lemma rep_mul (q : Q) (u : Q ⧸ P) :
    ∃ p : P, q * rep P u = rep P (q • u) * p.val := by
  have he : (QuotientGroup.mk (rep P (q • u)) : Q ⧸ P) = QuotientGroup.mk (q * rep P u) := by
    change (QuotientGroup.mk (rep P (q • u)) : Q ⧸ P) =
      q • (QuotientGroup.mk (rep P u) : Q ⧸ P)
    exact (Quotient.out_eq _).trans (congrArg (q • ·) (Quotient.out_eq u).symm)
  exact ⟨⟨_,QuotientGroup.eq.mp he⟩,(mul_inv_cancel_left _ _).symm⟩

variable [Fintype (Q ⧸ P)]

def trace (f : A →* A) : A →* A where
  toFun x := ∏ u : Q ⧸ P, A.ρ (rep P u) (f (A.ρ (rep P u)⁻¹ x))
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul,prod_mul_distrib]

lemma trace_respects (f : A →* A)
    (hf : (A.restrict P.subtype).Respects (A.restrict P.subtype) f) :
    A.Respects A (trace P f) := by
  intro q x
  change (∏ u : Q ⧸ P, A.ρ (rep P u) (f (A.ρ (rep P u)⁻¹ (A.ρ q x)))) =
    A.ρ q (∏ u : Q ⧸ P, A.ρ (rep P u) (f (A.ρ (rep P u)⁻¹ x)))
  rw [map_prod]
  symm
  apply Fintype.prod_equiv (MulAction.toPerm q)
  intro u
  obtain ⟨p,hp⟩ := rep_mul P q u
  have hq : (rep P (q • u))⁻¹ * q = p.val * (rep P u)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq,mul_assoc,hp,inv_mul_cancel_left]
  change A.ρ q (A.ρ (rep P u) (f (A.ρ (rep P u)⁻¹ x))) =
    A.ρ (rep P (q • u)) (f (A.ρ (rep P (q • u))⁻¹ (A.ρ q x)))
  have ht (a) : f (A.ρ p.val a) = A.ρ p.val (f a) := hf p a
  rw [← mul_apply,← mul_apply,hp,hq,mul_apply,mul_apply,ht]

lemma trace_size {B : Type} [Finite B] [Group B] (f : A →* B) (g : B →* A)
    (h : Function.Injective (trace P (A := A) (g.comp f))) :
    Nat.card A ≤ Nat.card B ^ P.index := by
  let w (a : A) (u : Q ⧸ P) := f (A.ρ (rep P u)⁻¹ a)
  have hw : Function.Injective w := by
    intro x y he
    apply h
    exact prod_congr rfl fun u _ => congrArg (fun z => A.ρ (rep P u) (g z)) (congrFun he u)
  rw [Subgroup.index_eq_card, ← Nat.card_fun]
  exact Nat.card_le_card_of_injective w hw

variable [Finite Q]

omit [Fintype (Q ⧸ P)] in
theorem Indec.transfer (hi : A.Indec) (hk : A.Killed m) (hg : IsPGroup p A)
    (hc : p.Coprime P.index)
    (bound : ∀ U : Act P, U.Killed m → U.Indec → Nat.card U ≤ b) :
    Nat.card A ≤ b ^ Nat.card Q := by
  let _ := Fintype.ofFinite (Q ⧸ P)
  let C := A.restrict P.subtype
  obtain ⟨d⟩ := pieces C (m := m) hk
  let t (i : d.ι) : A →* d.U i := (proj d.U i).comp d.e.toMonoidHom
  let s (i : d.ι) : d.U i →* A := d.e.symm.toMonoidHom.comp (incl d.U i)
  let f (i) := (s i).comp (t i)
  have hf (i) : C.Respects C (f i) :=
    (d.resp.symm.comp (incl_resp d.U i)).comp ((proj_resp d.U i).comp d.resp)
  have id (x : A) : ∏ i, f i x = x := by
    change ∏ i, d.e.symm (incl d.U i (proj d.U i (d.e x))) = x
    erw [← map_prod,incl_proj,d.e.symm_apply_apply]
  let g (i) := trace P (A := A) (f i)
  have key (x : A) : (∏ i, g i) x = x ^ P.index := by
    rw [MonoidHom.finsetProd_apply]
    change (∏ i, ∏ u : Q ⧸ P, A.ρ (rep P u) (f i (A.ρ (rep P u)⁻¹ x))) = _
    rw [prod_comm]
    simp only [← map_prod,id,apply_inv,prod_const,card_univ,Subgroup.index_eq_card,
      Nat.card_eq_fintype_card]
  have inj : Function.Injective (∏ i, g i : A →* A) := by
    intro x y he
    rw [key,key] at he
    exact (hg.powEquiv hc).injective he
  obtain ⟨i,_,ht⟩ := hi.factor g (fun i => trace_respects P _ (hf i)) univ inj
  have sz := trace_size P (A := A) (t i) (s i) ht
  have hb := bound (d.U i) (d.killed i) (d.ind i)
  have hp : P.index ≤ Nat.card Q := by
    rw [← P.index_mul_card]
    exact Nat.le_mul_of_pos_right _ Nat.card_pos
  exact sz.trans ((Nat.pow_le_pow_right Nat.card_pos hp).trans
    (Nat.pow_le_pow_left hb _))

end TwoProfiles.Tests.Act
