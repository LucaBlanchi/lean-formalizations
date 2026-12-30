module

public import Proofs.Stabilize.Residual
public import Proofs.Cost.Skeleton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform families of chains. A word chooses the inputs to every
exceptional gate. Ranks allow induction independently of chain lengths. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology Cost

abbrev Chains := ℕ → Seq
abbrev Words := ℕ → Word

def val (A : Chains) (i : Seq) : Seq := fun n => A n (i n)
def raw (x i : Seq) (n : ℕ) := lg (x n) / 2^i n
abbrev level (A : Chains) (i : Seq) := raw (val A i) i
def nextPos (s : Seq) : Seq := fun n => s n + 1
def lhs (W : Words) (s : Seq) : Seq := fun n => (W n).left (s n)
def rhs (W : Words) (s : Seq) : Seq := fun n => (W n).right (s n)

structure Series (A : Chains) (W : Words) (r : Seq) : Prop where
  chain : ∀ᶠ n in F, Chain (A n) (r n)
  mono : ∀ᶠ n in F, Monotone (A n)
  two : ∀ᶠ n in F, 2 ≤ A n 1
  word : ∀ᶠ n in F, Plays (A n) (r n) (W n)
  lower : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in F, δ ≤ level A r n
  few : ∃ M : ℕ, ∀ᶠ n in F, rank (A n) (r n) ≤ M

lemma high_eq {a : Seq} (m : Monotone a) (h : 2 ≤ a 1) {i : ℕ} (p : 0 < i) :
    high a i = a i := by
  induction i, p using Nat.le_induction with
  | base => exact max_eq_right (max_le h (m (Nat.zero_le _)))
  | succ i p ih => rw [high,ih,max_eq_right (m (by omega))]

lemma rank_run {a : Seq} {i j : ℕ} (h : j ≤ i) (e : rank a j = rank a i) :
    a i = a j ^ (2^(i-j)) := by
  induction i,h using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    have u := rank_mono a h
    rw [rank_step] at e
    split at e
    · rename_i eq
      rw [eq,ih e,←pow_mul,←pow_succ,show i.succ-j = i-j+1 by omega]
    omega

lemma raw_run {a : Seq} {i j : ℕ} (h : j ≤ i) (e : rank a j = rank a i) :
    scale a j = scale a i := by
  unfold scale
  rw [rank_run h e,lg_pow,Nat.cast_pow,Nat.cast_ofNat]
  conv_rhs => rhs;rw [←Nat.add_sub_of_le h,pow_add]
  field_simp

variable {A : Chains} {W : Words} {r i j k s : Seq}

lemma Series.positive (H : Series A W r) (h : ∀ᶠ n in F, i n ≤ r n) :
    ∀ᶠ n in F, 0 < val A i n :=
  (H.chain.and h).mono fun _ q => q.1.pos q.2

lemma Series.limit_pos (H : Series A W r) (h : ∀ᶠ n in F, i n ≤ r n)
    (p : ∀ᶠ n in F, 0 < i n) {v : ℝ} (l : Lim (level A i) v) : 0 < v := by
  obtain ⟨δ,pδ,b⟩ := H.lower
  refine pδ.trans_le (ge_of_tendsto l ?_)
  filter_upwards [H.chain,H.mono,H.two,h,p,b] with n a m t i' p' b'
  have e := a.mass_mono i' le_rfl
  unfold mass scale at e
  rw [high_eq m t p',high_eq m t (p'.trans_le i')] at e
  exact b'.trans e

lemma Series.drop (H : Series A W r) (h : ∀ᶠ n in F, i n ≤ r n)
    (l : ∀ᶠ n in F, i n ≤ s n) (g : Large (fun n => s n-i n)) :
    Lim (raw (val A i) s) 0 := by
  refine small_squeeze g ((H.positive h).mono fun _ p =>
    div_nonneg (lg_nonneg p) (by positivity)) ?_
  filter_upwards [H.chain,h,l] with n a hn ln
  have b := (a.unit hn).2
  unfold raw val
  rw [←scale_eq ln]
  exact div_le_div_of_nonneg_right b (by positivity)

lemma Series.wire (H : Series A W r) (h : ∀ᶠ n in F, i n ≤ r n)
    (l : ∀ᶠ n in F, i n ≤ s n) (c : Classified (level A i)) :
    Classified (raw (val A i) s) := by
  rcases finite_offset l with ⟨k,e⟩|g
  · refine (c.shift k).congr ?_
    filter_upwards [e] with n hn
    unfold level raw
    rw [hn,pow_add,div_div]
  exact ⟨_,log_zero,H.drop h l g⟩

lemma word_step (H : Series A W r) (h : ∀ᶠ n in F, s n < r n) :
    (∀ᶠ n in F, lhs W s n ≤ s n) ∧ (∀ᶠ n in F, rhs W s n ≤ s n) ∧
    ((∀ᶠ n in F, (W n).mul (s n) = true ∧
      val A (nextPos s) n = val A (lhs W s) n * val A (rhs W s) n) ∨
     (∀ᶠ n in F, val A (nextPos s) n = val A (lhs W s) n + val A (rhs W s) n)) := by
  have all := (H.word.and h).mono fun n e => e.1 (s n) e.2
  refine ⟨all.mono fun _ e => e.1,all.mono fun _ e => e.2.1,eventually_or ?_⟩
  filter_upwards [all] with n e
  have v := e.2.2
  split at v
  · exact Or.inl ⟨by assumption,v⟩
  exact Or.inr v

lemma last_gate {M : ℕ} (h : ∀ᶠ n in F, rank (A n) (i n) ≤ M)
    (p : ∀ᶠ n in F, 0 < rank (A n) (i n)) :
    ∃ k < M, ∃ s : Seq, ∀ᶠ n in F,
      s n = pos (A n) k ∧ s n < i n ∧ rank (A n) (s n) = k ∧
      rank (A n) (s n+1) = rank (A n) (i n) ∧ A n (s n+1) ≠ A n (s n)^2 := by
  obtain ⟨m,e⟩ := stable_value (s:=fun n => rank (A n) (i n)) h
  obtain ⟨n,u,v,w⟩ := (e.and (h.and p)).exists
  refine ⟨m-1,by omega,fun n => pos (A n) (m-1),?_⟩
  filter_upwards [e] with l el
  obtain ⟨b,_,g,f⟩ := pos_spec (show m-1 < rank (A l) (i l) by omega)
  exact ⟨rfl,b,f,by rw [rank_step,ite_eq_right g,f];omega,g⟩

end AMC.Stabilize
