module
public import Proofs.CosetCode
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Order.Zorn
@[expose] public section
noncomputable section
namespace FiniteResidual

open Set Cardinal

def Related (G H : Type) [Group G] [Group H] :=
  ∃ (L : Subgroup G) (K : Subgroup H), L.FiniteIndex ∧ K.FiniteIndex ∧ Nonempty (L ≃* K)

def R (r s : Bits) := Related (Model r) (Model s)

theorem symm {r s : Bits} (h : R r s) : R s r := by
  obtain ⟨L,K,hL,hK,⟨e⟩⟩ := h
  exact ⟨K,L,hK,hL,⟨e.symm⟩⟩

theorem refl (r : Bits) : R r r := ⟨⊤,⊤,inferInstance,inferInstance,⟨MulEquiv.refl _⟩⟩

theorem few (s : Bits) : Countable {r // R r s} := by
  have count : Countable P := FreeGroup.toWord_injective.countable
  have c : Countable (Model s) := (onto s).countable
  have one (r : {r // R r s}) : ∃ t : Code (Model s), decodes t = (kernel r.val : Set P) := by
    obtain ⟨L,K,hL,_,⟨e⟩⟩ := r.property
    obtain ⟨t,ht⟩ := encoding (q r.val) L (K.subtype.comp e.toMonoidHom)
      (K.subtype_injective.comp e.injective)
    exact ⟨t,ht.trans (by rw [q,QuotientGroup.ker_mk'])⟩
  choose t h using one
  exact Function.Injective.countable (f := t) (by
    intro a b e
    apply Subtype.ext
    apply Detector.injective
    apply SetLike.coe_injective
    rw [← h,← h,e])

theorem select : ∃ t : Bits → Bits, ∀ r s, r ≠ s → ¬ R (t r) (t s) := by
  let S := {M : Set Bits | M.Pairwise (fun r s => ¬ R r s)}
  obtain ⟨M,ok,maximal⟩ := zorn_subset S (by
    intro c sub chain
    refine ⟨⋃₀ c,?_,fun a ha => subset_sUnion_of_mem ha⟩
    intro r hr s hs ne
    obtain ⟨A,hA,h1⟩ := mem_sUnion.mp hr
    obtain ⟨B,hB,h2⟩ := mem_sUnion.mp hs
    rcases chain.total hA hB with h|h
    · exact (sub hB : B.Pairwise _) (h h1) h2 ne
    exact (sub hA : A.Pairwise _) h1 (h h2) ne)
  have covers (r : Bits) : ∃ s : M, R r s.val := by
    by_contra h
    have add : insert r M ∈ S := by
      apply (show M.Pairwise _ from ok).insert
      exact fun s hs _ => ⟨fun e => h ⟨⟨s,hs⟩,e⟩,fun e => h ⟨⟨s,hs⟩,symm e⟩⟩
    have hr : r ∈ M := maximal add (subset_insert r M) (mem_insert _ _)
    exact h ⟨⟨r,hr⟩,refl r⟩
  choose base near using covers
  have index (s : M) : ∃ f : {r // R r s.val} → ℕ, Function.Injective f := by
    have := few s.val
    exact Countable.exists_injective_nat _
  choose f inj using index
  let pair (r : Bits) : M × ℕ := (base r,f (base r) ⟨r,near r⟩)
  have aux {a b : M} (e : a = b) {r s : Bits} (hr : R r a.val) (hs : R s b.val)
      (k : f a ⟨r,hr⟩ = f b ⟨s,hs⟩) : r = s := by
    subst b; exact congrArg Subtype.val (inj _ k)
  have hi : Function.Injective pair := by
    intro r s e
    exact aux (congrArg Prod.fst e) (near r) (near s) (congrArg Prod.snd e)
  have le := mk_le_of_injective hi
  rw [mk_prod,lift_id,lift_id,mk_nat] at le
  have top : ℵ₀ ≤ #M := by
    by_contra! h
    have h' := le.trans (mul_le_mul' h.le (le_refl _))
    rw [aleph0_mul_aleph0,show #Bits = 𝔠 by simp [Bits]] at h'
    exact aleph0_lt_continuum.not_ge h'
  rw [mul_aleph0_eq top] at le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le
  exact ⟨fun r => (e r).val,fun r s ne => (show M.Pairwise _ from ok)
    (e r).property (e s).property (fun h => ne (e.injective (Subtype.ext h)))⟩

end FiniteResidual
