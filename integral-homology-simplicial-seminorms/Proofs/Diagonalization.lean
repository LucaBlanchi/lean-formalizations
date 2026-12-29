module

public import Proofs.Separation

@[expose] public section

namespace ZeroSeminorm.Obstruction

open Diagonal Digits
open scoped Classical commutatorElement
noncomputable section

structure Sample (E : Type) [Group E] (N : ℕ) where
  a : E
  b : E
  w : Bar.C E 3
  f : Bar.Co E 3
  hw : Bar.bd E 2 w = mark a b
  hn : ‖f‖ ≤ 1
  hx : f ∈ Exact (Bar.bd E 2)
  near : ‖w‖ ≤ f w + 1
  price : (N:ℝ) ≤ f w + 1

variable {E K κ ι : Type} [Group E] [Group K]

theorem sample (h : Costly E) (N : ℕ) : Nonempty (Sample E N) := by
  obtain ⟨a,b,_,⟨x,hx⟩,hl⟩ := h N
  obtain ⟨w,f,hw,hn,he,h₁,h₂⟩ := norming x hx hl
  exact ⟨⟨a,b,w,f,hw,hn,he,h₁,h₂⟩⟩

variable {j : Multiple ι E →* K} (p : Bridge j) {N : ι → ℕ}
    (S : ∀ i, Sample E (N i)) (k : ι → ℕ)

def assemble : Seq →ₗ[ℝ] Exact (Bar.bd K 2) :=
  p.up.comp (bundle k (fun i => (S i).f) (fun i => (S i).hn) (fun i => (S i).hx))

theorem assemble_bound (a : Seq) : ‖assemble p S k a‖ ≤ ‖a‖ :=
  (p.small _).trans (combine_bound k _ (fun i => (S i).hn) a)

def push (j : Multiple ι E →* K) (S : ∀ i, Sample E (N i)) (i : ι) :=
  Bar.induced j 3 (Bar.induced (inc i) 3 (S i).w)

theorem push_boundary (i : ι) : Bar.bd K 2 (push j S i) =
    mark (j (inc i ((S i).a))) (j (inc i ((S i).b))) := by
  rw [push,← Bar.induced_bd,← Bar.induced_bd,(S i).hw,map_mark,map_mark]

theorem assemble_on (a : Seq) (i : ι) :
    (assemble p S k a).val (push j S i) = a (k i) * (S i).f (S i).w := by
  change (p.up (bundle k (fun i => (S i).f) (fun i => (S i).hn)
    (fun i => (S i).hx) a)).val (push j S i) = _
  rw [push,p.on]
  change combine k (fun i => (S i).f) (fun i => (S i).hn) a _ = _
  rw [combine_on]
  obtain ⟨B,hB⟩ := (S i).hx
  rw [← hB,← hB (S i).w,← Bar.Averager.alt_bd,(S i).hw,fixed_mark]

variable {J : κ → Type} [∀ t, Group (J t)]
    (r s : Index J → FTwo) {j' : Multiple (Index J) E →* K} (p' : Bridge j')
    (R : ∀ i, Sample E (fee r s i)) (π : FTwo →* K)
    (hπ : ∀ i, π (r i) = j' (inc i ((R i).a)) ∧ π (s i) = j' (inc i ((R i).b)))

include hπ in
theorem test_all (a : Seq) (t : κ) (u : K →* J t) : tests a (assemble p' R Prod.fst a) u := by
  intro k n
  let i : Index J := (k,n,⟨t,fun z => u (π (FreeGroup.of z))⟩)
  have he : Bar.bd K 2 (push j' R i) = mark (π (r i)) (π (s i)) := by
    rw [push_boundary,(hπ i).1,(hπ i).2]
  obtain ⟨v,hv,hv'⟩ := cheap r s t u π k n _ he
  refine ⟨push j' R i,v,(R i).f (R i).w,hv,?_,?_,hv'.trans (R i).price,
    assemble_on p' R Prod.fst a i⟩
  · rw [he];exact norm_mark _ _
  · exact (induced_contract _ _).trans ((induced_contract _ _).trans (R i).near)

theorem distance [Countable κ] [Nonempty κ] [∀ t, Countable (J t)] [Countable E]
    (hc : Costly E) :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
      ∃ T : Seq →ₗᵢ[ℝ] EH (Bar.bd K 2), ∀ (a : Seq) (t : κ) (u : K →* J t)
        (X : EH (Bar.bd (J t) 2)), ‖a‖ ≤ ‖T a - pull u X‖ := by
  obtain ⟨r,s,h⟩ := appointments (Index J) E
  let S : ∀ i, Sample E (fee r s i) := fun i => Classical.choice (sample hc _)
  obtain ⟨K,g,π,hπ,j,⟨p⟩,hj⟩ := h (fun i => (S i).a) (fun i => (S i).b)
  let T := (Boundaries (Bar.bd K 2)).mkQ.comp (assemble p S Prod.fst)
  have hb (a : Seq) (t : κ) (u : K →* J t) (X : EH (Bar.bd (J t) 2)) :
      ‖a‖ ≤ ‖T a - pull u X‖ := separation (test_all r s p S π hj a t u) X
  refine ⟨K,g,⟨π,hπ⟩,⟨T,fun a => ?_⟩,hb⟩
  obtain ⟨t⟩ := ‹Nonempty κ›
  exact le_antisymm ((Submodule.Quotient.norm_mk_le _ _).trans (assemble_bound p S Prod.fst a))
    (by simpa only [map_zero,sub_zero] using hb a t 1 0)

end
end ZeroSeminorm.Obstruction
