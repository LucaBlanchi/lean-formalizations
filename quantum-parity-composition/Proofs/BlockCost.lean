module

public import Proofs.BlockMasks

/-! Balancing every block separately minimizes the largest weight in a
coset. For odd lengths the maximizer in that coset is unique. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Blocks
open Finset Code
open scoped Classical symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {n : I → ℕ} {r : ℕ}

theorem large (s : Finset (Domain n)) : ∃ t ∈ code n,cost n ≤ #(t ∆ s) := by
  let T := univ.filter (fun i => #(piece s i) ≤ n i/2)
  refine ⟨whole n T,mem_image.mpr ⟨T,mem_univ _,rfl⟩,?_⟩
  rw [weight,cost]
  refine sum_le_sum fun i _ => ?_
  simp only [T,mem_filter,mem_univ,true_and]
  split <;>omega

theorem balanced (n : I → ℕ) :
    ∃ s : Finset (Domain n),∀ i,#(piece s i) = n i/2 := by
  have one (i : I) : ∃ S : Finset (Fin (n i)),#S = n i/2 := by
    obtain ⟨T,_,hT⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin (n i))))
      (n:=n i/2) (by simp;omega)
    exact ⟨_,hT⟩
  choose S hS using one
  refine ⟨univ.sigma S,fun i => ?_⟩
  have e : piece (univ.sigma S) i = S i := by ext;simp [piece]
  rw [e,hS]

theorem range_eq (n : I → ℕ) : Fintype.card (Domain n) - radius (code n) = cost n := by
  apply le_antisymm
  · apply (full_coset (linear n)).mp
    obtain ⟨s,hs⟩ := balanced n
    have e : {t ∈ code n | cost n < #(t ∆ s)} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨ht,h⟩ := mem_filter.mp ht
      obtain ⟨T,_,rfl⟩ := mem_image.mp ht
      rw [weight,cost] at h
      exact h.not_ge (sum_le_sum fun i _ => by rw [hs];split <;>omega)
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (s:={m : ℕ | ∃ z,#{t ∈ code n | cost n < #(t ∆ z)} = m})
      ⟨s,by rw [e,card_empty]⟩
  have hm := (full_coset (linear n)).mpr le_rfl
  obtain ⟨s,hs⟩ := missing_attained (code n) (Fintype.card (Domain n) - radius (code n))
  obtain ⟨t,ht,he⟩ := large s
  by_contra! h
  have hp := card_pos.mpr (show {u ∈ code n | Fintype.card (Domain n) - radius (code n)
    < #(u ∆ s)}.Nonempty from ⟨t,mem_filter.mpr ⟨ht,h.trans_le he⟩⟩)
  omega

theorem one_missing [Nonempty I] (ho : ∀ i,n i % 2 = 1) :
    missing (code n) (cost n - 1) = 1 := by
  have hp : 0 < cost n := sum_pos (fun i _ => by have := ho i;omega) univ_nonempty
  have hn : missing (code n) (cost n - 1) ≠ 0 := by
    rw [Ne,full_coset (linear n),range_eq]
    omega
  obtain ⟨s,hs⟩ := balanced n
  have e : {t ∈ code n | cost n - 1 < #(t ∆ s)} ⊆ {whole n univ} := by
    intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    obtain ⟨T,_,rfl⟩ := mem_image.mp ht
    suffices T = univ by simp [this]
    apply eq_univ_of_forall
    intro i
    by_contra hi
    have he : #(whole n T ∆ s) < cost n := by
      rw [weight,cost]
      refine sum_lt_sum (fun j _ => by rw [hs];split <;>omega) ⟨i,mem_univ _,?_⟩
      rw [ite_eq_right hi,hs]
      have := ho i
      omega
    omega
  have hh : missing (code n) (cost n-1) ≤ #{t ∈ code n | cost n - 1 < #(t ∆ s)} :=
    Nat.sInf_le (s:={m : ℕ | ∃ z,#{t ∈ code n | cost n-1 < #(t ∆ z)} = m}) ⟨s,rfl⟩
  have he := (card_le_card e).trans_eq (card_singleton _)
  omega

theorem all_costs (hn : ∀ i,0 < n i) :
    sosCost (andParity n) = cost n ∧ Q (andParity n) 0 = cost n ∧ parallelCost (andParity n) = cost n := by
  obtain ⟨a,b,c,_⟩ := shift_cost (test (code n)) (first n)
  rw [as_code hn,a,b,c,← range_eq]
  exact common_cost (linear n)

theorem errors [Nonempty I] (ho : ∀ i,n i % 2 = 1) :
    let q := cost n - 1
    let e := 1/(1+((2:ℝ)^Fintype.card I-1)^2)
    sosError (andParity n) q = e ∧ error (andParity n) q = e ∧ parallelError (andParity n) q = e := by
  have hn : ∀ i,0 < n i := fun i => by have := ho i;omega
  obtain ⟨a,b,c⟩ := (shift_cost (test (code n)) (first n)).2.2.2 (cost n-1)
  have hd : 1 < #(code n) := by rw [size hn];exact one_lt_pow₀ (by decide) Fintype.card_pos.ne'
  have e := singleton_missing (linear n) hd (one_missing ho)
  simp only [as_code hn,a,b,c]
  simpa only [size hn,Nat.cast_pow,Nat.cast_ofNat] using e

end ParityComposition.Blocks
