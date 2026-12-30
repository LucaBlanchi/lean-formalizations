module

public import Proofs.Extend
public import Proofs.Unmark
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical

abbrev Proper (F K : Type) [Field F] [Field K] [Algebra F K] :=
  {W : Submodule F K // W ≠ ⊤}

variable {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ}

def generated (F : Type) [Field F] [Algebra F K] (h : n < finrank F K)
    (x : Fin n → K) : Proper F K :=
  ⟨Submodule.span F (Set.range x),fun he => h.not_ge (by
    simpa only [Fintype.card_fin] using finrank_le_of_span_eq_top he)⟩

lemma spans [FiniteDimensional F K] (h : n+1 = finrank F K) :
    Function.Surjective (generated F (show n < finrank F K by omega)) := by
  intro W
  let B := finBasis F W.val
  have hw : finrank F W.val ≤ n := by
    have e := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr W.property)
    rw [finrank_top] at e
    omega
  let x (i : Fin n) : K :=
    if e : i.val < finrank F W.val then (B ⟨_,e⟩).val else 0
  refine ⟨x,Subtype.ext ?_⟩
  change Submodule.span F (Set.range x) = W.val
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    unfold x
    split
    · exact Subtype.property _
    exact W.val.zero_mem
  have top := congrArg (Submodule.map W.val.subtype) B.span_eq
  rw [Submodule.map_span,Submodule.map_subtype_top] at top
  conv_lhs => rw [← top]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨⟨i.val,i.isLt.trans_le hw⟩,dite_eq_left i.isLt⟩

lemma generated_map (h : n < finrank F K) (S : K ≃ₗ[F] K) (x : Fin n → K) (z : K) :
    z ∈ (generated F h x).val ↔ S z ∈ (generated F h (S ∘ x)).val := by
  change z ∈ Submodule.span F (Set.range x) ↔ S z ∈ Submodule.span F (Set.range (S ∘ x))
  rw [Set.range_comp,← LinearEquiv.coe_coe,← Submodule.map_span,
    Submodule.map_equiv_eq_comap_symm,Submodule.mem_comap]
  simp

def Partial (a b : K) (W V : Submodule F K) :=
  ∃ S : K ≃ₗ[F] K, (∀ x, x ∈ W ↔ S x ∈ V) ∧ ∀ x ∈ W, S (a*x) = b*S x

lemma Partial.symm {W V : Submodule F K} {a b : K} (h : Partial a b W V) :
    Partial b a V W := by
  obtain ⟨S,hS,e⟩ := h
  refine ⟨S.symm,fun x => ?_,fun x hx => ?_⟩
  · simpa only [S.apply_symm_apply] using (hS (S.symm x)).symm
  · apply S.injective
    rw [S.apply_symm_apply,e _ (by simpa only [hS,S.apply_symm_apply] using hx),S.apply_symm_apply]

lemma Partial.trans {W V Z : Submodule F K} {a b c : K}
    (h : Partial a b W V) (k : Partial b c V Z) : Partial a c W Z := by
  obtain ⟨S,hS,e⟩ := h
  obtain ⟨T,hT,f⟩ := k
  exact ⟨S.trans T,fun x => (hS x).trans (hT _),fun x hx =>
    (congrArg T (e x hx)).trans (f _ ((hS _).mp hx))⟩

lemma matching [Fintype F] [Fintype K] (h : n+1 = finrank F K) (a b : K)
    (ha : n < (minpoly F a).natDegree) (hb : n < (minpoly F b).natDegree) :
    ∃ e : Proper F K ≃ Proper F K, ∀ W, Partial a b W.val (e W).val := by
  have hn : n < finrank F K := by omega
  obtain ⟨e,he⟩ := match_vectors (J := Fin n) (F := F) a b
    (by simpa only [Fintype.card_fin]) (by simpa only [Fintype.card_fin])
  let g := generated F hn (K := K)
  have : Finite (Submodule F K) := Finite.of_injective _ SetLike.coe_injective
  refine unmark g g e (fun W V => Partial a b W.val V.val) (spans h) (spans h) ?_
    (fun h₁ h₂ h₃ => h₁.trans (h₂.symm.trans h₃)) ?_
  · intro x
    obtain ⟨S,hs⟩ := he x
    have heq : e x = S ∘ x := funext fun i => (hs i).1.symm
    rw [heq]
    refine ⟨S,generated_map hn S x,?_⟩
    intro z hz
    change z ∈ Submodule.span F (Set.range x) at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      rw [(hs i).2,(hs i).1]
    | zero => simp
    | add x y _ _ h1 h2 => rw [mul_add,map_add,h1,h2,map_add,mul_add]
    | smul c x _ hx => rw [mul_smul_comm,map_smul,hx,map_smul,mul_smul_comm]
  · intro W V h
    obtain ⟨S,hS,_⟩ := h
    let r : (Fin n → K) ≃ (Fin n → K) := Equiv.arrowCongr (Equiv.refl _) S.toEquiv
    apply Nat.card_congr
    apply r.subtypeEquiv
    intro x
    have he : r x = S ∘ x := rfl
    rw [he,Subtype.ext_iff,Subtype.ext_iff]
    constructor
    · intro hw
      apply Submodule.ext
      intro y
      obtain ⟨y,rfl⟩ := S.surjective y
      exact (generated_map hn S x y).symm.trans ((Iff.of_eq
        (congrArg (fun L : Submodule F K => y ∈ L) hw)).trans (hS y))
    · intro hv
      apply Submodule.ext
      intro y
      exact (generated_map hn S x y).trans ((Iff.of_eq
        (congrArg (fun L : Submodule F K => S y ∈ L) hv)).trans (hS y).symm)

end TwoProfiles.Siblings
