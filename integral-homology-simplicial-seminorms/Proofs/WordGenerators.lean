module

public import Proofs.ShiftRows

@[expose] public section

namespace ZeroSeminorm.Words

open Primrec Filter Topology Digits Polar

variable {G : Type} [Group G]

/-- Every named generator is a cycle, including on invalid certificate codes. -/
theorem list_cycles (A : Names G) :
    ∃ c : ℕ → ℕ → Expr, Primrec₂ c ∧ ∀ n : ℕ,
      Set.range (fun j => value A (n+1) (c n j)) = LinearMap.ker (lower G ℤ n) := by
  classical
  obtain ⟨T,_,q,hq,e⟩ := test_cycles A
  let accept (n : ℕ) (w : Expr × T) := if q ((n,w.1),w.2) then w.1 else ([],[])
  let c (n j : ℕ) : Expr := Option.casesOn (Encodable.decode j : Option (Expr × T)) ([],[]) (accept n)
  have pe : Primrec₂ accept := Primrec₂.mk
    (Primrec.ite (hq.comp ((fst.pair (fst.comp snd)).pair (snd.comp snd))) (fst.comp snd) (const _))
  refine ⟨c, Primrec₂.mk (option_casesOn (Primrec.decode.comp snd) (const _)
    (Primrec₂.mk (pe.comp (fst.comp fst) snd))),fun n => ?_⟩
  ext x
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  constructor
  · rintro ⟨j,rfl⟩
    dsimp only [c]
    cases (Encodable.decode j : Option (Expr × T)) with
    | none => change lower G ℤ n (value A (n+1) ([],[])) = 0;simp
    | some w =>
      change lower G ℤ n (value A (n+1) (accept n w)) = 0
      unfold accept
      split
      · exact (e (n,w.1)).mpr ⟨w.2,‹_›⟩
      · simp
  · intro hx
    obtain ⟨v,rfl⟩ := (necessity A).2.2.2 (n+1) x
    obtain ⟨t,ht⟩ := (e (n,v)).mp hx
    refine ⟨Encodable.encode (v,t),?_⟩
    dsimp only [c]
    rw [Encodable.encodek]
    change value A (n+1) (accept n (v,t)) = _
    simp [accept,ht]

/-- Enumerate *all* cycles as names. A word in names is a pair of finite
lists giving the positive and negative occurrences. Both the relation
enumerator and the rate-free upper bounds work uniformly in the degree. -/
theorem presented_homology (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    (Homology G 0).FG ∧ (Homology G 1).FG ∧ (∀ x : Bar.C G 1, cost x = 0) ∧
    ∃ c : (n : ℕ) → ℕ → Chains ℤ G (n+1),
      (∀ n, Set.range (c n) = LinearMap.ker (lower G ℤ n)) ∧
      CE (fun a : ℕ × Form => ∃ y, lower G ℤ (a.1+1) y = evaluate (c a.1) a.2) ∧
      ∃ r : (ℕ × Form) → ℕ → Fraction, Primrec₂ r ∧ ∀ a,
        Antitone (amount ∘ r a) ∧
        Tendsto (amount ∘ r a) atTop (𝓝 (cost (real (evaluate (c a.1) a.2)))) := by
  obtain ⟨h₁,h₂,h₃,A,_,_,rel,r,pr,hr⟩ := effective_homology G
  obtain ⟨s,ps,hs⟩ := list_cycles A
  let c (n i : ℕ) := value A (n+1) (s n i)
  let t (a : ℕ × Form) : Data := (a.1+1,plus (bundle a.2.1 (s a.1)) (opp (bundle a.2.2 (s a.1))))
  have p : Primrec₂ (fun (a : ℕ × Form) i => s a.1 i) := Primrec₂.mk (ps.comp (fst.comp fst) snd)
  have pt : Primrec t := (nat_add.comp fst (const 1)).pair
    (plus_pr.comp (bundle_pr (fst.comp snd) p) (opp_pr.comp (bundle_pr (snd.comp snd) p)))
  have ht (a : ℕ × Form) : value A (a.1+1) (t a).2 = evaluate (c a.1) a.2 := by
    simp only [t,value_plus,value_opp,bundle_value,evaluate,c,sub_eq_add_neg]
  refine ⟨h₁,h₂,h₃,c,hs,(rel.comp pt).of_iff ?_,(fun a => r (t a)),
    Primrec₂.mk (pr.comp (pt.comp fst) snd),fun a => ?_⟩
  · intro a
    change (∃ y, lower G ℤ (a.1+1) y = value A (a.1+1) (t a).2) ↔ _
    rw [ht]
  · rw [← ht]
    exact hr (t a)

end ZeroSeminorm.Words
