module

public import Proofs.Stabilize.Series

/-! Every noninitial register has a positive dyadic logarithmic limit.
An exceptional step may use registers arbitrarily far back. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology Cost

variable {A : Chains} {W : Words} {r i j k s : Seq}

lemma control_zero {x : Seq} (h : Classified (raw x s)) :
    Controlled x s (fun _ => 0) := by
  intro _ _
  exact h.congr (Eventually.of_forall fun _ => by simp [zoom,raw])

lemma Series.first (H : Series A W r) (h : ∀ᶠ n in F, i n ≤ r n)
    (e : ∀ᶠ n in F, rank (A n) (i n) = 0) :
    Classified (level A i) := by
  refine Classified.zero.congr ?_
  filter_upwards [e,H.chain,h] with n he a _
  have u := rank_run (Nat.zero_le (i n)) ((rank_zero _).trans he.symm)
  simp [level,raw,val,u,a.1]

lemma Series.classify (H : Series A W r) (h : ∀ᶠ n in F, i n ≤ r n)
    {M : ℕ} (b : ∀ᶠ n in F, rank (A n) (i n) ≤ M) :
    Classified (level A i) := by
  induction M generalizing i with
  | zero => exact H.first h (b.mono fun _ e => Nat.eq_zero_of_le_zero e)
  | succ M ih =>
    rcases split_event (fun n => 0 < rank (A n) (i n)) with p|p
    case inr => exact H.first h (p.mono fun _ e => by omega)
    obtain ⟨k,hk,s,hs⟩ := last_gate b p
    have le : ∀ᶠ n in F, s n < r n := (hs.and h).mono fun _ e => e.1.2.1.trans_le e.2
    have from_parent (j : Seq) (l : ∀ᶠ n in F, j n ≤ s n) :
        (∀ᶠ n in F, 0 < val A j n) ∧ Classified (raw (val A j) (nextPos s)) := by
      have u : ∀ᶠ n in F, j n ≤ r n := (l.and le).mono fun _ e => le_trans e.1 e.2.le
      refine ⟨H.positive u,H.wire u (l.mono fun _ e => le_trans e (Nat.le_succ _)) (ih u ?_)⟩
      filter_upwards [l,hs] with n ln hn
      have := rank_mono (A n) ln
      rw [hn.2.2.1] at this
      omega
    have eq : level A (nextPos s) =ᶠ[F] level A i :=
      hs.mono fun _ e => raw_run e.2.1 e.2.2.2.1
    refine Classified.congr (x:=level A (nextPos s)) ?_ eq
    obtain ⟨l,u,g⟩ := word_step H le
    obtain ⟨pl,cl⟩ := from_parent _ l
    obtain ⟨pr,cr⟩ := from_parent _ u
    rcases g with g|g
    · refine (cl.add cr).congr ?_
      filter_upwards [pl,pr,g] with n a b c
      unfold level raw
      rw [c.2,lg_prod a b,add_div]
    have w := (control_zero cl).add (control_zero cr) pl pr
    have z := w 1
    simp only [zoom,pow_zero,mul_one] at z
    refine Classified.congr (z ?_) ?_
    · filter_upwards [g,le,H.chain] with n gn ln a
      rw [←gn]
      exact (a.unit ln).2
    filter_upwards [g] with n gn
    unfold level raw
    simp [gn,zoom]

lemma Series.known (H : Series A W r) (h : ∀ᶠ n in F, i n ≤ r n)
    (p : ∀ᶠ n in F, 0 < i n) : ∃ v, DyadicLog v ∧ 0 < v ∧ Lim (level A i) v := by
  obtain ⟨M,b⟩ := H.few
  obtain ⟨v,hv,l⟩ := H.classify h (M:=M)
    ((h.and b).mono fun n e => (rank_mono (A n) e.1).trans e.2)
  exact ⟨v,hv,H.limit_pos h p l,l⟩

lemma Series.controlled (H : Series A W r) (h : ∀ᶠ n in F, i n ≤ r n)
    (le : ∀ᶠ n in F, i n ≤ s n) (q : Seq) : Controlled (val A i) s q := by
  refine Controlled.dropped _ i _ _ le ?_
  rcases split_event (fun n => 0 < i n) with p|p
  · exact Or.inr (H.known h p)
  left
  filter_upwards [H.chain,p] with n a pn
  rw [val,Nat.eq_zero_of_le_zero (by omega : i n ≤ 0),a.1]

end AMC.Stabilize
