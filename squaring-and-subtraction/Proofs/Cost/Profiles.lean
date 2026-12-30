module

public import Proofs.Cost.Blend

/-! A finite extraction principle. A popular coordinate can be fixed.
Otherwise one test is smaller on every dyadic coordinate than a corresponding
witness, leaving an earlier profile for the integer projection. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset

lemma many_fiber {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ i ∈ S, f i ∈ T) {n : ℕ} (size : T.card*n < S.card) :
    ∃ j ∈ T, n < (S.filter fun i => f i = j).card := by
  classical
  by_contra! h
  have sub : S ⊆ T.biUnion (fun j => S.filter fun i => f i = j) :=
    fun i hi => mem_biUnion.mpr ⟨_,hf i hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  exact size.not_ge ((card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ h))

variable {α : Type} [DecidableEq α]

def costBound (m k d : ℕ) := (m*k+1)^m * (d+1)

def Pack (S : Finset ℕ) (L : Finset α) (k d : ℕ) (f : α → ℕ → ℕ) :=
  ∃ a ∈ S, ∃ t ∈ S, ∃ T : Finset ℕ, T ⊆ S ∧ T.Nonempty ∧ T.card ≤ L.card+1 ∧
    a+d ≤ t ∧ (∀ i ∈ T, a+d ≤ i) ∧ ∀ j ∈ L,
    (f j t = f j a ∧ ∀ i ∈ T, f j i = f j a) ∨ ∃ i ∈ T, f j i+k ≤ f j t

lemma extract_aux (L : Finset α) (f : α → ℕ → ℕ) (k d : ℕ) (U : Finset α) (S : Finset ℕ)
    (sub : U ⊆ L)
    (fixed : ∀ j ∈ L, j ∉ U → ∀ i ∈ S, ∀ t ∈ S, f j i = f j t)
    (size : (L.card*k+1)^U.card * (d+1) < S.card) :
    Pack S L k d f := by
  classical
  induction U using Finset.strongInductionOn generalizing S with
  | _ U ih =>
    have base : d+1 ≤ (L.card*k+1)^U.card * (d+1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have ns : S.Nonempty := card_pos.mp (by omega)
    let a := S.min' ns
    have ha : a ∈ S := S.min'_mem ns
    let V := S \ Ico a (a+d)
    have subV : V ⊆ S := sdiff_subset
    have large (t : ℕ) (ht : t ∈ V) : a+d ≤ t := by
      have l : a ≤ t := S.min'_le t (subV ht)
      have := (mem_sdiff.mp ht).2
      rw [mem_Ico] at this
      omega
    have cardV : S.card ≤ V.card+d := by
      have eq := card_sdiff_add_card_inter S (Ico a (a+d))
      have le := card_le_card (inter_subset_right (s₁:=S) (s₂:=Ico a (a+d)))
      rw [Nat.card_Ico] at le
      unfold V;omega
    have vn : V.Nonempty := card_pos.mp (by omega)
    choose c hc hmin using fun j => V.exists_min_image (f j) vn
    by_cases ok : ∃ t ∈ V, ∀ j ∈ U, f j (c j)+k ≤ f j t
    · obtain ⟨t,ht,ht'⟩ := ok
      let T := insert t (U.image c)
      have st : T ⊆ V := by
        intro i hi
        rcases mem_insert.mp hi with rfl|e
        · exact ht
        obtain ⟨j,_,rfl⟩ := mem_image.mp e
        exact hc j
      refine ⟨a,ha,t,subV ht,T,st.trans subV,insert_nonempty _ _,?_,large _ ht,
        fun i hi => large i (st hi),fun j hj => ?_⟩
      · exact (card_insert_le _ _).trans (Nat.add_le_add_right
          (card_image_le.trans (card_le_card sub)) _)
      by_cases h : j ∈ U
      · exact .inr ⟨_,mem_insert_of_mem (mem_image_of_mem c h),ht' _ h⟩
      exact .inl ⟨fixed j hj h t (subV ht) a ha,fun i hi => fixed j hj h i (subV (st hi)) a ha⟩
    push Not at ok
    have bad (t : ℕ) : ∃ j, t ∈ V → j ∈ U ∧ f j t < f j (c j)+k := by
      by_cases ht : t ∈ V
      · obtain ⟨j,hj,e⟩ := ok t ht
        exact ⟨j,fun _ => ⟨hj,e⟩⟩
      obtain ⟨i,hi⟩ := vn
      obtain ⟨j,_⟩ := ok i hi
      exact ⟨j,fun h => (ht h).elim⟩
    choose b hb using bad
    let g (t : ℕ) := (b t,f (b t) t-f (b t) (c (b t)))
    have mem (t : ℕ) (ht : t ∈ V) : g t ∈ U ×ˢ range k := by
      obtain ⟨h,e⟩ := hb t ht
      have := hmin (b t) t ht
      exact mem_product.mpr ⟨h,mem_range.mpr (show f (b t) t-f (b t) (c (b t)) < k by omega)⟩
    let p := (L.card*k+1)^(U.card-1)*(d+1)
    have huge : (U ×ˢ range k).card*p < V.card := by
      have hp : 0 < U.card := by obtain ⟨t,ht⟩ := vn;exact card_pos.mpr ⟨_,(hb t ht).1⟩
      have pp : d+1 ≤ p := Nat.le_mul_of_pos_left _ (by positivity)
      rw [show (L.card*k+1)^U.card*(d+1) = L.card*k*p+p by
        unfold p;rw [←add_one_mul,← mul_assoc,←pow_succ',Nat.sub_add_cancel hp]] at size
      rw [card_product,card_range]
      have := Nat.mul_le_mul_right p (Nat.mul_le_mul_right k (card_le_card sub))
      omega
    obtain ⟨⟨j,v⟩,hj,big⟩ := many_fiber _ _ g mem huge
    have ju := (mem_product.mp hj).1
    let W := V.filter (fun i => g i = (j,v))
    have sw : W ⊆ S := (filter_subset _ _).trans subV
    have eq (i : ℕ) (hi : i ∈ W) : f j i = v + f j (c j) := by
      obtain ⟨h,e⟩ := mem_filter.mp hi
      unfold g at e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      rw [e₁] at e₂
      have := hmin j i h
      omega
    have next : Pack W L k d f := by
      refine ih (U.erase j) (erase_ssubset ju) W ((erase_subset _ _).trans sub) ?_
        (by rw [card_erase_of_mem ju];exact big)
      intro l hl out i hi t ht
      by_cases e : l = j
      · subst l;rw [eq i hi,eq t ht]
      exact fixed l hl (fun z => out (mem_erase.mpr ⟨e,z⟩)) i (sw hi) t (sw ht)
    obtain ⟨x,hx,t,ht,T,sT,hT,rest⟩ := next
    exact ⟨x,sw hx,t,sw ht,T,sT.trans sw,hT,rest⟩

lemma extract (L : Finset α) (f : α → ℕ → ℕ) (k d : ℕ) (S : Finset ℕ)
    (size : costBound L.card k d < S.card) :
    Pack S L k d f :=
  extract_aux L f k d L S (Subset.rfl) (fun _ hj no => (no hj).elim) size

end AMC.Cost
