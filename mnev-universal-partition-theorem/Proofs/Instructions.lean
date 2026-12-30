module

public import Proofs.Blocks

@[expose] public noncomputable section

namespace Mnev.Layout

variable {W N K : Type} [Fintype W] [Fintype K]

def cp {i j : Tag W K} (lt : num i < num j) (d a b : Fin 5) (hd : 0 < d)
    (ab : a < b) : Rule (Mark W K) :=
  ⟨M i 0,M i d,M j a,M j b,none,inside _ hd,inside _ ab,before lt _ _,by simp⟩

def rp (i : Tag W K) (d b : Fin 5) (hd : 1 < d) (db : d < b) : Rule (Mark W K) :=
  ⟨M i 1,M i 2,M i d,M i b,some (M i 0),
    inside _ (by decide),inside _ db,inside _ hd, by
      intro t ht; obtain rfl := Option.some.inj ht; exact inside _ (by decide)⟩

def tick (i : Tag W K) (a b : Fin 5) (ha : 0 < a) (ab : a < b) : Rule (Mark W K) :=
  ⟨M start 0,M start 1,M i a,M i b,none,inside _ (by decide),inside _ ab,
    by change 5*0 + 0 < 5*num i + a.val; omega,by simp⟩

def standard (i : W) (last : Rule (Mark W K)) : Fin 5 → Rule (Mark W K) :=
  ![cp ((to_val i).trans (to_gate i i)) 1 0 1 (by decide) (by decide),
    tick (gate i) 1 2 (by decide) (by decide),tick (gate i) 2 3 (by decide) (by decide),
    tick (gate i) 3 4 (by decide) (by decide),last]

/-- Fixed width program. Unused slots duplicate a valid instruction. -/
def instructions (c : Circuit W N K) : Tag W K → Fin 5 → Rule (Mark W K)
  | .inl _ =>
    let t := tick start 1 2 (by decide) (by decide)
    ![t,t,tick start 2 3 (by decide) (by decide),tick start 3 4 (by decide) (by decide),t]
  | .inr (.inl i) =>
    let t := cp (to_val i) 1 0 2 (by decide) (by decide)
    ![t,rp (val i) 2 3 (by decide) (by decide),t,tick (val i) 3 4 (by decide) (by decide),t]
  | .inr (.inr (.inl i)) =>
    match c.gate i with
    | .input => standard i (tick (gate i) 1 2 (by decide) (by decide))
    | .two => standard i (cp (to_gate i i) 3 0 2 (by decide) (by decide))
    | .three => standard i (cp (to_gate i i) 3 0 3 (by decide) (by decide))
    | .add j k =>
      ![cp (to_gate j i) 3 0 1 (by decide) (by decide),
        cp (to_gate k i) 3 1 2 (by decide) (by decide),
        tick (gate i) 2 3 (by decide) (by decide),
        tick (gate i) 3 4 (by decide) (by decide),
        cp (to_gate i i) 3 0 2 (by decide) (by decide)]
    | .mul j k =>
      ![cp (to_gate j i) 1 0 1 (by decide) (by decide),
        cp (to_gate j i) 2 0 2 (by decide) (by decide),
        cp (to_gate k i) 3 0 3 (by decide) (by decide),
        rp (gate i) 3 4 (by decide) (by decide),
        cp (to_gate i i) 3 0 4 (by decide) (by decide)]
  | .inr (.inr (.inr k)) =>
    let t := cp (to_test (c.pos k) k) 3 0 1 (by decide) (by decide)
    ![t,cp (to_test (c.neg k) k) 3 1 2 (by decide) (by decide),
      tick (test k) 2 3 (by decide) (by decide),tick (test k) 3 4 (by decide) (by decide),t]

abbrev Rules (_c : Circuit W N K) := Tag W K × Fin 5

def program (c : Circuit W N K) : Program (Mark W K) (Rules c) K where
  rule := Function.uncurry (instructions c)
  test := probe c
  disjoint := by intro i j; simp [probe,M,test]

set_option maxHeartbeats 1500000 in
lemma follows_print {c : Circuit W N K} {y : W → ℝ} (hy : c.Ok y)
    {v : Mark W K → ℝ} (hv : prints c y v) (j : Rules c) : ((program c).rule j).holds v := by
  have move (t : Tag W K) (a b : Fin 5) : v (M t a) - v (M t b) =
      cells c y t a - cells c y t b := by rw [← hv,← hv]; ring
  have nz (i) : y i ≠ 0 := (zero_lt_one.trans (hy i).1).ne'
  rcases j with ⟨(_|i|i|k),s⟩
  · change (instructions c start s).holds v
    fin_cases s <;>
      simp [start,instructions,tick,Rule.holds,move,cells,row5] <;> ring
  · change (instructions c (val i) s).holds v
    fin_cases s <;>
      simp [val,instructions,cp,rp,tick,Rule.holds,move,cells,row5,start]
    field_simp [nz]
    ring
  · have eq := (hy i).2
    change (instructions c (gate i) s).holds v
    cases e : c.gate i <;> rw [e] at eq <;> simp only [Gate.accept] at eq <;>
      fin_cases s <;>
      simp [gate,instructions,e,standard,cp,rp,tick,Rule.holds,move,cells,row5,start,val,gateRow,eq] <;>
      field_simp [nz] <;> ring
  · change (instructions c (test k) s).holds v
    fin_cases s <;>
      simp [test,instructions,cp,tick,Rule.holds,move,cells,row5,start,val]
    ring

end Mnev.Layout
