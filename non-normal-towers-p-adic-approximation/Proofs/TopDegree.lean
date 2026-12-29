module

public import Proofs.Ranks

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Mapping

variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (GroupAt p)}

abbrev Wedge (p : ℕ) (H : Subgroup (GroupAt p)) :=
  ∀ i : Roles p, Cellular (A := magnitude p i) (actionAt H i)

def freeRank (p : ℕ) (H : Subgroup (GroupAt p)) : ℕ := Module.finrank ℤ (Wedge p H)

def awayOrder (p : ℕ) (H : Subgroup (GroupAt p)) : ℕ := Nat.card (Away p (Wedge p H))

def splitOption {ι : Type} (M : Option ι → Type) [∀ i, AddCommGroup (M i)] :
    (∀ i, M i) ≃+ M none × (∀ i, M (some i)) where
  toEquiv := Equiv.piOptionEquivProd
  map_add' _ _ := rfl

theorem rank_proof (h : IsOpenP p H) : freeRank p H = Btwo H := by
  have := open_index h
  let M := fun i : Roles p => Cellular (A := magnitude p i) (actionAt H i)
  have he : ∀ i, Finite (M (some i)) :=
    fun i => mapping_finite (b := i.val) (open_orders h (some i))
  rw [freeRank, (splitOption M).toIntLinearEquiv.finrank_eq,rank_free_finite]
  exact torus_rank (open_orders h none)

lemma pair_prod {p : ℕ} (f : Roles p → ℕ) (he : f none = 1) :
    (∏ i, f i) = combine p (f (primaryRole p)) (f (secondaryRole p)) := by
  rw [Fintype.prod_option,he,one_mul]
  by_cases h : p = 2
  · subst p
    have hu : (Finset.univ : Finset {b : Bool // b = false ∨ (2 : ℕ) = 2}) =
        {⟨false,Or.inl rfl⟩,⟨true,Or.inr rfl⟩} := by
      ext ⟨(_|_),_⟩ <;> simp
    rw [hu]
    simp [primaryRole,secondaryRole,combine]
  · have hu : (Finset.univ : Finset {b : Bool // b = false ∨ p = 2}) =
        {⟨false,Or.inl rfl⟩} := by
      ext ⟨(_|_),h'⟩ <;> simp; exact h (h'.resolve_left (by decide))
    rw [hu]
    simp [primaryRole,combine,h]

theorem torsion_proof (h : IsOpenP p H) : awayOrder p H = Ttwo (heights p) H := by
  have := open_index h
  rw [awayOrder,away_pi]
  let f (i : Roles p) : ℕ := Nat.card (Away p (Cellular (A := magnitude p i) (actionAt H i)))
  have he : f none = 1 := torus_torsion (open_orders h none)
  have hm (i : {b : Bool // b = false ∨ p = 2}) :
      f (some i) = cost p (heights p) H (some i) i.val := by
    rw [cost,dite_eq_left this]
    exact mapping_torsion (b := i.val) (open_orders h (some i))
  rw [pair_prod f he,Ttwo,combine,combine,primaryRole,hm]
  by_cases h2 : p = 2
  · rw [secondaryRole,dite_eq_left h2,hm]
  · rw [ite_eq_right h2,ite_eq_right h2]

end NonNormalTower
