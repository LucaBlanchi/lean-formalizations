module

public import Proofs.ProdCounts
public import Proofs.Reps

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical Finset
variable {Q T G : Type} [Group Q] [Group T] [Group G]

lemma retr {A : Act Q} {ι : Type} [Fintype ι] (U : ι → Act Q) (hu : ∀ i, (U i).Indec)
    (h : A.Indec) (t : A →* pi U) (r : pi U →* A) (ht : A.Respects (pi U) t)
    (hr : (pi U).Respects A r) (he : ∀ x, r (t x) = x) :
    ∃ i, A.Equivalent (U i) := by
  let f (i : ι) := r.comp ((incl U i).comp ((proj U i).comp t))
  have hf (i) : A.Respects A (f i) := hr.comp ((incl_resp U i).comp ((proj_resp U i).comp ht))
  have e : (∏ i, f i) = MonoidHom.id A := by
    ext x
    simp only [MonoidHom.finsetProd_apply, f,MonoidHom.comp_apply,← map_prod,incl_proj,he,
      MonoidHom.id_apply]
  obtain ⟨i,_,hi⟩ := h.factor f hf univ (by rw [e]; exact Function.injective_id)
  let s := (proj U i).comp t
  have hs : A.Respects (U i) s := (proj_resp U i).comp ht
  have hinj : Function.Injective s := fun _ _ he => hi (congrArg (fun x => r (incl U i x)) he)
  have hc := h.reverse_card (s := s) (u := r.comp (incl U i)) (hu i) hs (hr.comp (incl_resp U i)) hi
  exact ⟨i,MulEquiv.ofBijective s ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hinj,le_antisymm (Nat.card_le_card_of_injective _ hinj) hc⟩),hs⟩

variable [Finite Q] (P : Subgroup Q)

lemma carved {A : Act P} {B : Act Q} {m : ℕ} (d : Pieces (B.restrict P.subtype) m)
    (h : A.Indec) (e : (coinduce P A).Equivalent B) : ∃ i, A.Equivalent (d.U i) := by
  obtain ⟨e,he⟩ := e
  have hs : ((coinduce P A).restrict P.subtype).Respects (B.restrict P.subtype) e :=
    fun p x => he p.val x
  refine retr d.U d.ind h ((e.trans d.e).toMonoidHom.comp (insert P A))
    ((evaluate P A).comp (e.trans d.e).symm.toMonoidHom)
    (d.resp.comp (hs.comp (insert_resp P A))) ((evaluate_resp P A).comp (hs.symm.comp d.resp.symm)) ?_
  intro x
  exact (congrArg (evaluate P A) ((e.trans d.e).symm_apply_apply (insert P A x))).trans (eval_insert P A x)

lemma component_list {k : ℕ} (hk : 1 < k) (B : Act Q) (hb : Nat.card B = k ^ P.index) :
    ∃ (I : Type) (_ : Finite I) (U : I → Act P), Nat.card I ≤ P.index ∧
      ∀ A : Act P, Nat.card A = k → A.Indec → (coinduce P A).Equivalent B →
        ∃ i, A.Equivalent (U i) := by
  obtain ⟨d⟩ := pieces (B.restrict P.subtype) (m := Nat.card B) (fun _ => pow_card_eq_one')
  let S := univ.filter (fun i => Nat.card (d.U i) = k)
  refine ⟨S,inferInstance,fun i => d.U i.val,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    have e : Nat.card B = ∏ i, Nat.card (d.U i) :=
      (Nat.card_congr d.e.toEquiv).trans (Nat.card_pi (β := fun i => (d.U i).M))
    apply (pow_le_pow_iff_right₀ hk).mp
    rw [← hb]
    apply le_trans _ (le_of_eq e.symm)
    refine le_trans (b := ∏ i ∈ S, Nat.card (d.U i)) ?_
      (prod_le_prod_of_subset_of_one_le (subset_univ S) fun _ _ _ => Nat.card_pos)
    rw [prod_congr rfl (fun i hi => (mem_filter.mp hi).2 : ∀ i ∈ S, Nat.card (d.U i) = k),
      prod_const]
  · intro A ha hi he
    obtain ⟨i,hi⟩ := carved P d hi he
    exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,(Nat.card_congr hi.choose.toEquiv).symm.trans ha⟩⟩,hi⟩

end TwoProfiles.Tests.Act
