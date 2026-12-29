module
public import Proofs.Words
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Finset.Sort

@[expose] public section
open List
namespace SpectralRadii

abbrev Letter := Fin 65

/-- The alphabet has positive size. -/
theorem letterCount : NeZero 65 := ⟨by decide⟩


/-- A fixed pattern in a cyclic word can be sought by rotating the pattern
rather than the word. Thus the loss is its length k, independent of l. -/
theorem move_cut {w v : List Letter} {k : ℕ} (hv : v.length = k) (hk : 0 < k)
    (h : ∃ w', v <+ w' ∧ w' ~r w) :
    ∃ r : Fin k, v.rotate r.val <+ w := by
  have H : Relation.Comp List.Sublist List.IsRotated v w := h
  rw [← List.comp_isRotated_sublist] at H
  obtain ⟨v',hrot,hsub⟩ := H
  obtain ⟨n,rfl⟩ := hrot
  exact ⟨⟨n % v.length,Nat.mod_lt _ (hv.symm ▸ hk) |>.trans_eq hv⟩,by
    simp only [rotate_mod]; exact hsub⟩

noncomputable def assign {l k : ℕ} (v : List Letter) (S : Finset (Fin l))
    (j : Fin l) : Letter :=
  if h : S.card = k ∧ j ∈ S then
    v[((S.orderIsoOfFin h.1).symm ⟨j,h.2⟩).val]?.getD 0
  else 0

theorem assignment {l k : ℕ} {v : List Letter} (hv : v.length = k)
    (w : Fin l → Letter) (h : v <+ List.ofFn w) :
    ∃ S : Finset (Fin l), S.card = k ∧ ∀ j ∈ S, w j = assign (k := k) v S j := by
  subst k
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  let g := f.trans (Fin.castOrderIso (List.length_ofFn (f := w))).toOrderEmbedding
  let S := Finset.univ.image g
  have hs : S.card = v.length := by simp [S,Finset.card_image_of_injective _ g.injective]
  have hg (i) : g i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have he : g = S.orderEmbOfFin hs := Finset.orderEmbOfFin_unique' hs hg
  refine ⟨S,hs,?_⟩
  intro j hj
  let i := (S.orderIsoOfFin hs).symm ⟨j,hj⟩
  have hi : g i = j := by
    rw [he]
    exact congrArg Subtype.val ((S.orderIsoOfFin hs).apply_symm_apply ⟨j,hj⟩)
  have heq : v.get i = w (g i) := by
    rw [hf i,List.get_ofFn]
    rfl
  rw [hi] at heq
  rw [← heq,assign,dite_eq_left ⟨hs,hj⟩]
  change v.get i = v[i.val]?.getD 0
  simp

theorem forced_of_cyclic {W : Words} {x y : Bits} {k : ℕ}
    (v : Fin 65 → List Letter) (hv : ∀ i, (v i).length = k) (hk : 0 < k)
    (cyc : ∀ l, ∀ w ∈ W y l \ W x l, ∃ i w', v i <+ w' ∧ w' ~r List.ofFn w) :
    Forced W x y k := by
  intro l
  let p := fun s : Fin 65 × Fin k => (v s.1).rotate s.2.val
  refine ⟨fun i S => assign (k := k) (p (finProdFinEquiv.symm i)) S,?_⟩
  intro w hw
  obtain ⟨i,hi⟩ := cyc l w hw
  obtain ⟨r,hr⟩ := move_cut (hv i) hk hi
  refine ⟨finProdFinEquiv (i,r),?_⟩
  simp only [Equiv.symm_apply_apply]
  exact assignment (v := p (i,r)) (by simp [p,hv]) w hr

end SpectralRadii
