module

public import Proofs.Stabilize.Transport
import Mathlib.Tactic.Positivity

/-! Decompose the suffix after the cut. A gate with a parent far back
keeps that entire parent in the residual, regardless of its size. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology Cost

def root (A B : Chains) (i : Seq) (n : ℕ) := RootAt (A n) (B n) (i n)
def cert (A B : Chains) (d i : Seq) (n : ℕ) := d n < i n → root A B i n

variable {A B : Chains} {W : Words} {r i j d s : Seq} {v : ℝ}

structure CutFamily (A B : Chains) (W : Words) (d r : Seq) (v : ℝ) : Prop
    extends Series A W r where
  skips : ∀ᶠ n in F, Skips (A n) (B n) (W n) (d n) (r n)
  below : ∀ᶠ n in F, d n < r n
  vpos : 0 < v
  base : Lim (level A d) v

abbrev Late (A B : Chains) (d : Seq) (v : ℝ) (i : Seq) :=
  Model d (level A d) v (val A i) i (cert A B d i)

abbrev Input (A B : Chains) (d : Seq) (v : ℝ) (i s : Seq) :=
  Model d (level A d) v (val A i) s (root A B i)

lemma CutFamily.far (H : CutFamily A B W d r v)
    (h : ∀ᶠ n in F, i n ≤ r n) (l : ∀ᶠ n in F, i n ≤ s n) (g : Large (fun n => s n-i n)) :
    Input A B d v i s := by
  have p := H.positive h
  refine ⟨0,val A i,⟨0,1,by decide,by norm_num⟩,p,p,by simpa using H.drop h l g,
    ?_,?_,fun q _ => H.controlled h l q,?_⟩
  · filter_upwards [p] with n hn
    rw [zero_mul];exact div_nonneg (lg_nonneg hn) (by positivity)
  · filter_upwards [H.skips,H.two,H.mono,H.chain] with n sk t m a
    intro e
    rw [zero_mul] at e
    have z : i n = 0 := by
      by_contra! ne
      have u : 1 < val A i n := t.trans (m (show 1 ≤ i n by omega))
      exact (div_pos (lg_pos u) (by positivity : 0 < (2:ℝ)^s n)).ne e
    unfold root RootAt
    rw [z,Nat.zero_sub,sk.chain.1,a.1,one_pow]
  intro q _
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => by simp [err,raw,zoom])

lemma CutFamily.input (H : CutFamily A B W d r v)
    (h : ∀ᶠ n in F, i n ≤ r n) (l : ∀ᶠ n in F, i n ≤ s n)
    (g : Large (fun n => s n-d n)) (ih : (∀ᶠ n in F, d n ≤ i n) → Late A B d v i) :
    Input A B d v i s := by
  rcases finite_offset l with ⟨k,e⟩|u
  · have t : ∀ᶠ n in F, d n < i n := by
      filter_upwards [e,g.eventually (eventually_gt_atTop k)] with n en hn
      omega
    exact (ih (t.mono fun _ x => x.le)).shift e (t.mono fun _ x hf => hf x)
  exact H.far h l u

lemma CutFamily.gate (H : CutFamily A B W d r v)
    (h : ∀ᶠ n in F, s n < r n) (g : Large (fun n => s n-d n))
    (ex : ∀ᶠ n in F, A n (s n+1) ≠ A n (s n)^2)
    (ih : ∀ j : Seq, (∀ᶠ n in F, j n ≤ s n) → (∀ᶠ n in F, d n ≤ j n) → Late A B d v j) :
    Late A B d v (nextPos s) := by
  have gt : Large (fun n => nextPos s n - d n) :=
    tendsto_atTop_mono (fun n => Nat.sub_le_sub_right (Nat.le_succ (s n)) _) g
  have parent (j : Seq) (u : ∀ᶠ n in F, j n ≤ s n) : Input A B d v j (nextPos s) :=
    H.input ((u.and h).mono fun _ e => e.1.trans e.2.le)
      (u.mono fun _ e => e.trans (Nat.le_succ _)) gt (ih j u)
  obtain ⟨l,u,e⟩ := word_step H.toSeries h
  have f := parent _ l
  have k := parent _ u
  rcases e with e|e
  · refine (f.product k ?_).congr (e.mono fun _ z => z.2.symm)
    filter_upwards [H.skips,ex,h,e,g.eventually (eventually_gt_atTop 0)] with n sk neq hn en gn
    intro x y _
    unfold root RootAt lhs at x
    unfold root RootAt rhs at y
    unfold root RootAt nextPos
    have eq := en.2
    unfold val lhs rhs nextPos at eq
    rw [Nat.add_sub_cancel,sk.step _ (by omega) hn,ite_eq_right neq,mul_pow,x,y,eq]
  exact (f.sum k H.vpos gt).congr (e.mono fun _ z => z.symm)

lemma CutFamily.run (H : CutFamily A B W d r v) (f : Late A B d v j)
    (l : ∀ᶠ n in F, d n ≤ j n) (u : ∀ᶠ n in F, j n ≤ i n) (h : ∀ᶠ n in F, i n ≤ r n)
    (e : ∀ᶠ n in F, rank (A n) (j n) = rank (A n) (i n)) :
    Late A B d v i :=
  f.extend u (by
    filter_upwards [H.skips,l,u,h,e] with n s a b c r
    exact s.run a b c r) ((u.and e).mono fun _ z => rank_run z.1 z.2)

lemma CutFamily.late (H : CutFamily A B W d r v)
    (l : ∀ᶠ n in F, d n ≤ i n) (h : ∀ᶠ n in F, i n ≤ r n)
    {M : ℕ} (b : ∀ᶠ n in F, rank (A n) (i n) ≤ M) (sep : Separated A d M) :
    Late A B d v i := by
  induction M using Nat.strong_induction_on generalizing i with
  | h M ih =>
    rcases split_event (fun n => rank (A n) (d n) = rank (A n) (i n)) with eq|ne
    · have f : Late A B d v d := start _ _ (H.positive (H.below.mono fun _ t => t.le))
        H.base (Eventually.of_forall fun _ e => (lt_irrefl _ e).elim)
      exact H.run f (Eventually.of_forall fun _ => le_rfl) l h eq
    have p : ∀ᶠ n in F, 0 < rank (A n) (i n) := by
      filter_upwards [l,ne] with n ln en
      have := rank_mono (A n) ln
      omega
    obtain ⟨k,hk,s,hs⟩ := last_gate b p
    have ds : ∀ᶠ n in F, d n ≤ s n := by
      filter_upwards [hs,ne,l] with n sn en ln
      by_contra! z
      have := rank_mono (A n) (show s n+1 ≤ d n from z)
      have := rank_mono (A n) ln
      omega
    have gap : Large (fun n => s n - d n) := by
      rcases sep k hk with e|e
      · obtain ⟨n,a,c,g⟩ := (e.and (ds.and hs)).exists
        omega
      exact e.congr' (hs.mono fun _ en => by simp only [en.1])
    have st : ∀ᶠ n in F, s n < r n := (hs.and h).mono fun _ w => w.1.2.1.trans_le w.2
    refine H.run (H.gate st gap (hs.mono fun _ e => e.2.2.2.2) ?_)
      (ds.mono fun _ e => e.trans (Nat.le_succ _)) (hs.mono fun _ e => e.2.1) h
      (hs.mono fun _ e => e.2.2.2.1)
    intro j js dj
    refine ih k hk dj ((js.and st).mono fun _ e => e.1.trans e.2.le) ?_
      (fun p hp => sep p (hp.trans hk))
    exact (js.and hs).mono fun n e => (rank_mono (A n) e.1).trans_eq e.2.2.2.1

end AMC.Stabilize
