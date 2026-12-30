module

public import Proofs.DegreeCount

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]


abbrev Irr (p n : ℕ) [Fact p.Prime] :=
  {f : Polynomial (ZMod p) // f.Monic ∧ Irreducible f ∧ f.natDegree = n}

def Select (a : Irr p n → Degree p n K) := ∀ f, minpoly (ZMod p) (a f).val = f.val

namespace Pencil

open Finset Polynomial

lemma select [Finite K] (h : finrank (ZMod p) K = n) : ∃ a : Irr p n → Degree p n K, Select a := by
  apply Classical.axiomOfChoice (fun (f : Irr p n) => show ∃ x : Degree p n K,
    minpoly (ZMod p) x.val = f.val from ?_)
  let _ : Fact (Irreducible f.val) := ⟨f.property.2.1⟩
  have hn := f.property.1.ne_zero
  have he : finrank (ZMod p) (AdjoinRoot f.val) = n := by
    rw [(AdjoinRoot.powerBasis hn).finrank,AdjoinRoot.powerBasis_dim,f.property.2.2]
  obtain ⟨e⟩ : Nonempty (AdjoinRoot f.val →ₐ[ZMod p] K) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rw [he,h])
  have hm : minpoly (ZMod p) (e (AdjoinRoot.root f.val)) = f.val := by
    rw [minpoly.algHom_eq _ e.injective,AdjoinRoot.minpoly_root hn,
      f.property.1.leadingCoeff,inv_one,map_one,mul_one]
  exact ⟨⟨_,by rw [hm,f.property.2.2]⟩,hm⟩

lemma select_inj {a : Irr p n → Degree p n K} (ha : Select a) : Function.Injective a := by
  intro i j h
  exact Subtype.ext (by rw [← ha,← ha,h])

lemma irr_count [Finite K] (hn : 2 ≤ n) (h : finrank (ZMod p) K = n)
    (a : Irr p n → Degree p n K) (ha : Select a) :
    weight p n = ((Nat.card (Irr p n) * n : ℕ) : ℤ) := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofInjective _ (select_inj ha)
  let F (x : Degree p n K) : Irr p n :=
    ⟨minpoly (ZMod p) x.val,minpoly.monic (Algebra.IsIntegral.isIntegral _),
      minpoly.irreducible (Algebra.IsIntegral.isIntegral _),x.property⟩
  have fiber (i) : Nat.card {x // F x = i} = n := by
    let e : {x // F x = i} ≃ i.val.rootSet K := {
      toFun x := ⟨x.val.val,mem_rootSet.mpr ⟨i.property.1.ne_zero,by
        rw [← show minpoly (ZMod p) x.val.val = i.val from congrArg Subtype.val x.property,
          minpoly.aeval]⟩⟩
      invFun y := by
        have eq := minpoly.eq_of_irreducible_of_monic i.property.2.1 (mem_rootSet.mp y.2).2 i.property.1
        exact ⟨⟨y.val,by rw [← eq,i.property.2.2]⟩,Subtype.ext eq.symm⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,← ha i]
    exact (card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable _ _)
      (IsGalois.splits _ _)).trans (a i).property
  rw [count_degree (by omega) h,card_sum F]
  simp only [fiber,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]

end Pencil
end TwoProfiles.Families
