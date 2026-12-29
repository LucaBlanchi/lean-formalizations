module

public import Proofs.Cocycle

@[expose] public noncomputable section

namespace LampKernel

open Classical Finsupp

def parity (u : Lamp) : ZMod 2 := u.sum fun _ x => x

theorem parity_add (u v : Lamp) : parity (u+v) = parity u + parity v :=
  sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem parity_shift (i : ℤ) (u : Lamp) : parity (shift i u) = parity u :=
  sum_equivMapDomain _ _ _

theorem parity_single (a : ZMod 2) : parity (single 0 a) = a :=
  sum_single_index rfl

abbrev Pair := ZMod 2 × ZMod 2
abbrev Triple := ZMod 2 × ZMod 2 × ZMod 2

def labels (x : Lamp × Lamp × ℤ) : Triple := (parity x.1, parity x.2.1, x.2.2)

theorem labels_surjective : Function.Surjective labels := by
  rintro ⟨x,y,z⟩
  refine ⟨(single 0 x, single 0 y, z.val),?_⟩
  simp [labels, parity_single]

theorem two_labels (p : FreeGroup (Fin 2) → Triple)
    (h : ∀ u v, p (u*v) = p u + p v) : ¬ Function.Surjective p := by
  let f : Pair → Triple := fun r => r.1 • p (FreeGroup.of 0) + r.2 • p (FreeGroup.of 1)
  have f_add (r s : Pair) : f (r+s) = f r + f s := by
    simp only [f, Prod.fst_add, Prod.snd_add, add_smul]
    abel
  have p_zero : p 1 = 0 := by simpa using h 1 1
  have in_span (u : FreeGroup (Fin 2)) : ∃ r, f r = p u := by
    induction u using FreeGroup.induction_on with
    | one => exact ⟨(0,0), by simp [f, p_zero]⟩
    | of i =>
      fin_cases i
      · exact ⟨(1,0), by simp [f]⟩
      · exact ⟨(0,1), by simp [f]⟩
    | inv_of i ih =>
      obtain ⟨r, hr⟩ := ih
      have hh := h (FreeGroup.of i) (FreeGroup.of i)⁻¹
      rw [mul_inv_cancel, p_zero] at hh
      refine ⟨-r, ?_⟩
      apply add_left_cancel (a := p (FreeGroup.of i))
      rw [← hh, ← hr, ← f_add, add_neg_cancel]
      simp [f]
    | mul u v hu hv =>
      obtain ⟨r,hr⟩ := hu
      obtain ⟨s,hs⟩ := hv
      exact ⟨r+s, by rw [f_add,hr,hs,h]⟩
  intro hp
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨u,rfl⟩ := hp x
    exact in_span u
  have c := Fintype.card_le_of_surjective f hf
  norm_num [Triple, Pair, ZMod.card] at c

theorem three_required {G : Type} [Group G] (he : CentralExtension G)
    (φ : FreeGroup (Fin 2) →* G) : ¬ Function.Surjective φ := by
  obtain ⟨_,π,_,_,_,hs,hm,_⟩ := he
  intro h
  refine two_labels (labels ∘ π ∘ φ) ?_ (labels_surjective.comp (hs.comp h))
  intro x y
  simp [Function.comp_def, hm, labels, parity_add, parity_shift]

end LampKernel
