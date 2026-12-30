module
public import Proofs.Permutations.Random

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}
open Equiv
variable {a b : Perm V}

/-- Every vertex can be reached by forward steps in the two permutations. -/
theorem reachable (he : expands (fun _ => ()) a b 256) (x y : V) :
    Relation.ReflTransGen (fun v w => w = a v ∨ w = b v) x y := by
  let R := Relation.ReflTransGen (fun v w => w = a v ∨ w = b v)
  let S := univ.filter (R x)
  have hc : ∀ v ∈ S, a v ∈ S ∧ b v ∈ S := by
    intro v hv
    have hh : R x v := (mem_filter.mp hv).2
    exact ⟨mem_filter.mpr ⟨mem_univ _,hh.tail (Or.inl rfl)⟩,
      mem_filter.mpr ⟨mem_univ _,hh.tail (Or.inr rfl)⟩⟩
  have inv (u : Perm V) (hu : ∀ v ∈ S, u v ∈ S) (v : V) (h : u v ∈ S) : v ∈ S := by
    have hm : S.map u.toEmbedding = S := eq_of_subset_of_card_le
      (by intro w hw; obtain ⟨z,hz,rfl⟩ := mem_map.mp hw; exact hu z hz) (card_map _).ge
    have hh : u v ∈ S.map u.toEmbedding := hm.symm ▸ h
    obtain ⟨w,hw,heq⟩ := mem_map.mp hh
    exact u.injective heq ▸ hw
  have no (E : Finset V) (hh : ∀ v ∈ E, a v ∈ E ∧ b v ∈ E) (hn : E.Nonempty) :
      Fintype.card V < 2 * E.card := by
    by_contra! h
    have hx := he.2 () E (by simp [colour]) (by simpa [colour] using h)
    have hz : exits a b E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
      exact h₂.elim (fun h => h (hh v h₁).1) (fun h => h (hh v h₁).2)
    rw [hz,card_empty,mul_zero] at hx
    exact (card_pos.mpr hn).not_ge hx
  by_contra hy
  have h₁ := no S hc ⟨x,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have h₂ := no Sᶜ (fun v hv => ⟨mem_compl.mpr (fun h => (mem_compl.mp hv)
      (inv a (fun z hz => (hc z hz).1) v h)),
    mem_compl.mpr (fun h => (mem_compl.mp hv) (inv b (fun z hz => (hc z hz).2) v h))⟩)
    ⟨y,mem_compl.mpr fun h => hy (mem_filter.mp h).2⟩
  rw [card_compl] at h₂
  omega

end SoficEntropy.Permutations
