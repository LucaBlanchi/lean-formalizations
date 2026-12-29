module

public import Proofs.JoinFaces

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Join

def chain (n : ℕ) : Chains (ZMod 2) (singular n) (2*n) :=
  ∑ a : Letter n, Finsupp.single (top a).down 1

theorem support_bound (n : ℕ) : (chain n).support.card ≤ 2^n := by
  classical
  have he : (chain n).support ⊆ univ.image (fun a : Letter n => (top a).down) := by
    intro x hx
    by_contra hn
    simp only [mem_image,mem_univ,true_and,not_exists] at hn
    apply Finsupp.mem_support_iff.mp hx
    rw [chain, Finsupp.finsetSum_apply]
    exact sum_eq_zero fun a _ => Finsupp.single_eq_of_ne (fun h => hn a h.symm)
  simpa [Letter] using (card_le_card he).trans card_image_le

def facet (n i : ℕ) (a : Letter (n+1)) : Chains (ZMod 2) (singular (n+1)) (2*n+1) :=
  Finsupp.single (face (n := 2*n+1) i (top a).down) 1

private theorem twice {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (z : M) :
    z + z = 0 := by
  have h : (1:ZMod 2) + 1 = 0 := by decide
  have hh := congrArg (fun r : ZMod 2 => r • z) h
  simpa only [add_smul, one_smul, zero_smul] using hh

theorem end_boundary (n : ℕ) : ∑ a : Letter (n+1), facet n 0 a = 0 := by
  refine sum_involution (fun a _ => opposite a) ?_ ?_ ?_ ?_
  · intro a _
    unfold facet
    rw [end_swap]
    exact twice _
  · intro a _ _
    exact opposite_ne a
  · intro a _
    exact mem_univ _
  · intro a _
    funext j
    simp [opposite]

theorem pair_boundary (j : Fin (n+1)) :
    (∑ a : Letter (n+1), facet n (2*j.val+1) a) +
      (∑ a : Letter (n+1), facet n (2*j.val+2) a) = 0 := by
  have he : ∑ a : Letter (n+1), facet n (2*j.val+1) a =
      ∑ a : Letter (n+1), facet n (2*j.val+2) a := by
    let e : Equiv.Perm (Letter (n+1)) := ⟨flip j, flip j, flip_flip _, flip_flip _⟩
    refine Fintype.sum_equiv e _ _ fun a => ?_
    change facet n _ a = facet n _ (flip j a)
    unfold facet
    rw [pair_swap]
  rw [he]
  exact twice _

theorem pairs_vanish {M : Type*} [AddCommGroup M] (f : ℕ → M) (n : ℕ)
    (h : ∀ i < n, f (2*i+1) + f (2*i+2) = 0) :
    ∑ i ∈ range (2*n+1), f i = f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, sum_range_succ, sum_range_succ,
      add_assoc, h n (Nat.lt_succ_self _), add_zero]
    exact ih fun i hi => h i (by omega)

theorem cycle (n : ℕ) : RelativeCycle ⊥ (chain n) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [← mem_cycles]
    change chain (n+1) ∈ cycles (ZMod 2) ⊥ (2*n+1+1)
    rw [cycles, Submodule.mem_comap]
    suffices h : Finsupp.linearCombination (ZMod 2) (boundary (n := 2*n+1) (ZMod 2))
        (chain (n+1)) = 0 by rw [h]; exact zero_mem _
    have h1 : (-1:ZMod 2) = 1 := by decide
    simp only [chain,map_sum,Finsupp.linearCombination_single,one_smul,boundary,h1,one_pow]
    rw [sum_comm]
    let f := fun i => ∑ a : Letter (n+1), facet n i a
    change ∑ i ∈ range (2*(n+1)+1), f i = 0
    exact (pairs_vanish f (n+1) (fun i hi => pair_boundary ⟨i,hi⟩)).trans (end_boundary n)

def alpha (n : ℕ) : homology (ZMod 2) (⊥ : (singular n).Subcomplex) (2*n) :=
  ⟨(relations (ZMod 2) (⊥ : (singular n).Subcomplex) (2*n)).mkQ (chain n),
    Submodule.mem_map.mpr ⟨chain n,(mem_cycles ⊥ (chain n)).mpr (cycle n), rfl⟩⟩

end Join

end
end CapVolume.Projective
