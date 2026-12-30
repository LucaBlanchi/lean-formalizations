module

public import Proofs.NoiseMinors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

def Regular (F : Matrix κ ι ℂ) (k : ℕ) := ∀ S : Finset ι, S.card=k → PosDef (gram F S)

omit [DecidableEq ι] [DecidableEq κ] in
theorem Regular.sub (h : Regular F k) (hk : k ≤ Fintype.card ι) (hs : S.card ≤ k) :
    PosDef (gram F S) := by
  obtain ⟨T,ht,_,hc⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by rwa [card_univ])
  let e (i : S) : T := ⟨i,ht i.property⟩
  have he : Injective e := fun _ _ he => Subtype.ext (congrArg (Subtype.val : T → ι) he)
  exact (h T hc).submatrix he

omit [DecidableEq κ] in
theorem Regular.minor (h : Regular F k) (hk : k ≤ Fintype.card ι) (hs : S.card ≤ k) :
    0 < Noise.minor F S := (Complex.pos_iff.mp (h.sub hk hs).det_pos).1

section
variable {α : Type} [Fintype α] {u : α → ι}

structure Growth (S T : Finset ι) (u : α → ι) : Prop where
  subset : S ⊆ T
  mem : ∀ i, u i ∈ T
  fresh : ∀ i, u i ∉ S
  inj : Injective u
  card : T.card = Fintype.card α + S.card

omit [Fintype ι] [DecidableEq ι] in
def Growth.relabel (h : Growth S T u) : α ⊕ S ≃ T := by
  let f : α ⊕ S → T := Sum.elim (fun i => ⟨u i,h.mem i⟩)
    (fun j => ⟨j,h.subset j.property⟩)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩)
  · rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (h.inj (congrArg (Subtype.val : T → ι) he))
    · have hh : u a = b.val := congrArg (Subtype.val : T → ι) he
      exact (h.fresh a (hh.symm ▸ b.property)).elim
    · have hh : u b = a.val := congrArg (Subtype.val : T → ι) he.symm
      exact (h.fresh b (hh.symm ▸ a.property)).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : T → ι) he))
  simp [h.card]

omit [Fintype ι] in
theorem growth_one {i : ι} (hi : i ∉ S) : Growth S (insert i S) (fun _ : Unit => i) :=
  ⟨subset_insert _ _,fun _ => mem_insert_self _ _,fun _ => hi,
    fun _ _ _ => Subsingleton.elim _ _,by simp [card_insert_of_notMem hi,add_comm]⟩

omit [Fintype ι] in
theorem growth_two {i l : ι} (hi : i ∉ S) (hl : l ∉ S) (hil : i ≠ l) :
    Growth S (insert i (insert l S)) (fun b : Bool => if b then i else l) := by
  refine ⟨(subset_insert _ _).trans (subset_insert _ _),?_,?_,?_,?_⟩
  · intro b;cases b <;> simp
  · intro b;cases b <;> simp [hi,hl]
  · intro a b; cases a <;> cases b <;> simp [hil,hil.symm]
  rw [card_insert_of_notMem (by simp [hil,hi]),card_insert_of_notMem hl,Fintype.card_bool]
  omega

end


end Noise

end ManovaMoments
