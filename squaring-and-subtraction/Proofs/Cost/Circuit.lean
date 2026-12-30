module

public import Proofs.Cost.ReplayMask
import Mathlib.Tactic.Positivity

/-! The integer replay and the convex circuit have the same normalized entries. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset

abbrev Label := ℕ × ℕ
abbrev Profile := Label → ℕ
def full : Mask := fun _ => true

def wire (K : Mask) (f : Profile) (j : Label) (x : ℝ) :=
  if K j then x / 2^f j else 0

def Circuit (m : ℕ) (g : Word) (f : Profile) (K : Mask) (X : ℕ → ℝ) : Prop :=
  X 0 = 0 ∧ ∀ k < m, g.left k ≤ k ∧ g.right k ≤ k ∧
    Gate (g.mul k) (wire K f (k,0) (X (g.left k))) (wire K f (k,1) (X (g.right k)))
      (wire K f (k,2) 1) (X (k+1))

def compact (a : ℕ → ℕ) (w : Word) : Word :=
  ⟨fun k => rank a (w.left (pos a k)),fun k => rank a (w.right (pos a k)),
    fun k => w.mul (pos a k)⟩

variable {a b : ℕ → ℕ} {r i j k M m : ℕ} {w g : Word} {K : Mask}

lemma masked_full (ha : Chain a r) (p : Plays a r w) : Masked a a r w full := by
  refine ⟨ha.1,fun i hi => ?_⟩
  split
  · assumption
  simpa only [update,full,ite_true] using (p i hi).2.2

lemma update_gate (w : Word) (K : Mask) (i k x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    Gate (w.mul i)
      (lg (if K (k,0) then x else 1) / 2^(i+1))
      (lg (if K (k,1) then y else 1) / 2^(i+1))
      (if K (k,2) then 1 / 2^(i+1) else 0)
      (lg (update w K i k x y) / 2^(i+1)) := by
  let u := if K (k,0) then x else 1
  let v := if K (k,1) then y else 1
  have hu : 0 < u := by unfold u;split <;> omega
  have hv : 0 < v := by unfold v;split <;> omega
  cases h : w.mul i
  · cases e : K (k,2)
    · have eq : update w K i k x y = max u v := by simp [update,u,v,h,e]
      rw [eq]
      have g : lg (max u v) / 2^(i+1) = max (lg u / 2^(i+1)) (lg v / 2^(i+1)) := by
        rcases le_total u v with a|a
        · rw [max_eq_right a,max_eq_right (div_le_div_of_nonneg_right (lg_mono hu a) (by positivity))]
        rw [max_eq_left a,max_eq_left (div_le_div_of_nonneg_right (lg_mono hv a) (by positivity))]
      rw [g]
      exact max_gate _ _
    have eq : update w K i k x y = u+v := by simp [update,u,v,h,e]
    rw [eq]
    exact sum_gate hu hv _
  have eq : update w K i k x y = u*v := by simp [update,u,v,h]
  rw [eq,lg_prod hu hv,add_div]
  rfl

lemma Masked.circuit (h : Masked a b r w K) (ha : Chain a r) (p : Plays a r w) :
    Circuit (rank a r) (compact a w) (param a w) K (trace a b) := by
  refine ⟨by simp [trace,atRank_zero,scale,h.1],fun k hk => ?_⟩
  obtain ⟨lt,at',ne,rk⟩ := pos_spec hk
  let i := pos a k
  obtain ⟨l,m,_⟩ := p i lt
  have l' : rank a (w.left i) ≤ k := (rank_mono a l).trans_eq rk
  have m' : rank a (w.right i) ≤ k := (rank_mono a m).trans_eq rk
  refine ⟨l',m',?_⟩
  have aux (c : Label) (j : ℕ) (hj : j ≤ i) (e : param a w c = i+1-j) :
      wire K (param a w) c (trace a b (rank a j)) =
        lg (if K c then b j else 1)/2^(i+1) := by
    rw [wire,e,trace_eq (fun _ ht => h.squares ht) (hj.trans lt.le),scale]
    split
    · exact scale_eq (by omega)
    simp
  have time : wire K (param a w) (k,2) 1 = if K (k,2) then 1/2^(i+1) else 0 := rfl
  have last : trace a b (k+1) = lg (update w K i k (b (w.left i)) (b (w.right i))) / 2^(i+1) := by
    rw [trace,at',scale,h.2 _ lt,ite_eq_right ne,rk]
  change Gate (w.mul i) (wire K (param a w) (k,0) (trace a b (rank a (w.left i))))
    (wire K (param a w) (k,1) (trace a b (rank a (w.right i)))) _ _
  rw [aux (k,0) _ l rfl,aux (k,1) _ m rfl,time,last]
  exact update_gate _ _ _ _ _ _ (h.le ha p (l.trans lt.le)).1 (h.le ha p (m.trans lt.le)).1

lemma common_circuit {s : ℕ} {v : Word} {c : ℕ → ℕ}
    (pw : Plays a r w) (pv : Plays b s v)
    (h : rank a r ≤ M) (l : rank b s ≤ M) (eq : shape M a r w = shape M b s v)
    (hb : Chain b s) (hm : Masked b c s v K) :
    Circuit (rank a r) (compact a w) (param b v) K (trace b c) := by
  obtain ⟨e,step⟩ := shape_eq pw pv h l eq
  have z := hm.circuit hb pv
  refine ⟨z.1,fun k hk => ?_⟩
  obtain ⟨mo,le,ri⟩ := step k hk
  simp only [compact,mo,le,ri]
  exact z.2 k (hk.trans_eq e)

lemma trace_bounds {C : ℕ} (ha : Chain a r) (mono : Monotone a) (two : 2 ≤ a 1)
    (large : 1 / (2:ℝ)^C ≤ scale a r) (hk : k ≤ rank a r) :
    trace a a k ∈ Set.Icc (0:ℝ) 1 ∧ (0 < k → 1 / (2:ℝ)^C ≤ trace a a k) := by
  have le := atRank_le hk
  refine ⟨ha.unit le,fun kp => ?_⟩
  have p : 0 < atRank a k := by
    by_contra! h
    have := rank_atRank hk
    rw [Nat.eq_zero_of_le_zero h,rank_zero] at this
    omega
  have eq : high a (atRank a k) = a (atRank a k) := by
    have lo := two.trans (mono p)
    have aux (i : ℕ) (hi : i ≤ atRank a k) : high a i ≤ a (atRank a k) := by
      induction i with
      | zero => rw [high];exact max_le lo (mono hi)
      | succ i ih => rw [high];exact max_le (ih (by omega)) (mono hi)
    exact le_antisymm (aux _ le_rfl) (le_high le_rfl)
  have := ha.mass_mono le le_rfl
  unfold mass scale at this
  rw [eq] at this
  exact large.trans ((div_le_div_of_nonneg_right (lg_mono (ha.pos le_rfl) (le_high le_rfl))
    (by positivity)).trans this)

end AMC.Cost
