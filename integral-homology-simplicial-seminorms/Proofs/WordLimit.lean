module

public import Proofs.WordNecessity

@[expose] public section

namespace ZeroSeminorm.Words

open Primrec Filter Topology Digits

noncomputable section

abbrev Fraction := ℕ × ℕ
def amount (q : Fraction) : ℝ := q.1 / (q.2+1:ℝ)
def smaller (p q : Fraction) : Fraction :=
  if p.1*(q.2+1) ≤ q.1*(p.2+1) then p else q

theorem smaller_pr : Primrec₂ smaller :=
  Primrec₂.mk (Primrec.ite (nat_le.comp
    (nat_mul.comp (fst.comp fst) (nat_add.comp (snd.comp snd) (const 1)))
    (nat_mul.comp (fst.comp snd) (nat_add.comp (snd.comp fst) (const 1)))) fst snd)

theorem amount_smaller (p q : Fraction) :
    amount (smaller p q) = min (amount p) (amount q) := by
  have H : amount p ≤ amount q ↔ p.1*(q.2+1) ≤ q.1*(p.2+1) := by
    unfold amount
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  unfold smaller
  split
  · exact (min_eq_left (H.mpr ‹_›)).symm
  · exact (min_eq_right (not_le.mp (mt H.mp ‹_›)).le).symm

theorem between {x y : ℝ} (h : 0 ≤ x) (g : x < y) : ∃ q, x < amount q ∧ amount q < y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (y - x))
  have L := (div_lt_iff₀ (sub_pos.mpr g)).mp hn
  let z := x * (n + 1 : ℝ)
  refine ⟨(⌊z⌋₊+1,n),?_,?_⟩
  · simp only [amount,Nat.cast_succ]
    exact (lt_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _)
  · simp only [amount,Nat.cast_succ]
    apply (div_lt_iff₀ (by positivity)).mpr
    have H := Nat.floor_le (show 0 ≤ z from mul_nonneg h (by positivity))
    unfold z at *
    nlinarith

theorem approximate {α : Type} [Primcodable α] (f : α → ℝ) (M : α → ℕ)
    (lp : Primrec M) (h0 : ∀ a, 0 ≤ f a) (hm : ∀ a, f a ≤ M a)
    (h : CE (fun a : α × Fraction => f a.1 < amount a.2)) :
    ∃ r : α → ℕ → Fraction, Primrec₂ r ∧ ∀ a,
      Antitone (amount ∘ r a) ∧ Tendsto (amount ∘ r a) atTop (𝓝 (f a)) := by
  classical
  obtain ⟨T,_,q,hq,e⟩ := h
  let b (a : α) : Fraction := (M a,0)
  have pb : Primrec b := lp.pair (const 0)
  have hb (a : α) : f a ≤ amount (b a) := by simpa [amount,b] using hm a
  let extend (a : α) (w : Fraction × T) := if q ((a,w.1),w.2) then w.1 else b a
  have pe : Primrec₂ extend := Primrec₂.mk
    (Primrec.ite (hq.comp ((fst.pair (fst.comp snd)).pair (snd.comp snd))) (fst.comp snd) (pb.comp fst))
  let step (a : α) (i : ℕ) : Fraction := Option.casesOn (Encodable.decode i : Option (Fraction × T)) (b a) (extend a)
  have ps : Primrec₂ step := Primrec₂.mk
    (option_casesOn (Primrec.decode.comp snd) (pb.comp fst) (Primrec₂.mk
      (pe.comp (fst.comp fst) snd)))
  let seq (a : α) (i : ℕ) : Fraction := Nat.rec (b a) (fun n prev => smaller prev (step a n)) i
  have pr : Primrec₂ seq := nat_rec (g := fun a p => smaller p.2 (step a p.1)) pb
    (Primrec₂.mk (smaller_pr.comp (snd.comp snd) (ps.comp fst (fst.comp snd))))
  refine ⟨seq,pr,?_⟩
  intro a
  have E (i : ℕ) : amount (seq a (i+1)) = min (amount (seq a i)) (amount (step a i)) :=
    amount_smaller _ _
  have low (i : ℕ) : f a ≤ amount (step a i) := by
    unfold step
    cases (Encodable.decode i : Option (Fraction × T)) with
    | none => exact hb a
    | some w =>
      change f a ≤ amount (extend a w)
      unfold extend
      split
      · exact le_of_lt ((e (a,w.1)).mpr ⟨w.2,‹_›⟩)
      · exact hb a
  have L (i : ℕ) : f a ≤ amount (seq a i) := by
    induction i with
    | zero => exact hb a
    | succ i ih => rw [E];exact le_min ih (low i)
  have anti : Antitone (amount ∘ seq a) :=
    antitone_nat_of_succ_le (fun i => (E i).le.trans (min_le_left _ _))
  refine ⟨anti,tendsto_order.mpr ⟨fun x hx => Eventually.of_forall (fun i => hx.trans_le (L i)),?_⟩⟩
  intro y hy
  obtain ⟨r,h₁,h₂⟩ := between (h0 a) hy
  obtain ⟨t,ht⟩ := (e (a,r)).mp h₁
  let k := Encodable.encode (r,t)
  have hh : step a k = r := by
    unfold step k
    rw [Encodable.encodek]
    change extend a (r,t) = r
    simp [extend,ht]
  filter_upwards [eventually_ge_atTop (k+1)] with i hi
  refine (anti hi).trans_lt ?_
  rw [Function.comp_apply,E,hh]
  exact (min_le_right _ _).trans_lt h₂

theorem decreases {G : Type} [Group G] (A : Names G) :
    ∃ r : Data → ℕ → Fraction, Primrec₂ r ∧ ∀ a,
      Antitone (amount ∘ r a) ∧
      Tendsto (amount ∘ r a) atTop (𝓝 (cost (real (value A a.1 a.2)))) := by
  refine approximate (fun a : Data => cost (real (value A a.1 a.2))) (fun a => mass a.2)
    (mass_pr.comp snd) ?_ ?_ (necessity A).2.2.1
  · exact fun _ => le_cost _ _ (fun _ => norm_nonneg _)
  · intro a
    exact (cost_le _ 0).trans (by simpa using mass_le A a.1 a.2)

end
end ZeroSeminorm.Words

namespace ZeroSeminorm.Words

open Digits Bar Filter Topology

/-- All conclusions in the necessity direction of Theorem B. -/
theorem effective_homology (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    (Homology G 0).FG ∧ (Homology G 1).FG ∧ (∀ x : C G 1, cost x = 0) ∧
    ∃ A : Names G,
      (∀ n : ℕ, Function.Surjective (value A n)) ∧
      CE (fun a : Data => lower G ℤ a.1 (value A (a.1+1) a.2) = 0) ∧
      CE (fun a : Data => ∃ y, lower G ℤ a.1 y = value A a.1 a.2) ∧
      ∃ r : Data → ℕ → Fraction, Primrec₂ r ∧ ∀ a,
        Antitone (amount ∘ r a) ∧
        Tendsto (amount ∘ r a) atTop (𝓝 (cost (real (value A a.1 a.2)))) := by
  obtain ⟨h₁,h₂,h₃,A,e,b,_,s⟩ := necessary G
  exact ⟨h₁,h₂,h₃,A,s,e,b,decreases A⟩

end ZeroSeminorm.Words
