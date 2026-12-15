module

public import Matrices.QuarticD4
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

namespace Matrices.Quartic
open DihedralGroup

/-- Cyclic order on the four labels u, -u, w, -w. -/
def position : Fin 4 → ZMod 4 := ![0,2,1,3]
def vertex (j : ZMod 4) : Fin 4 :=
  if j = 0 then 0 else if j = 1 then 2 else if j = 2 then 1 else 3

def motion (d : DihedralGroup 4) (j : ZMod 4) : ZMod 4 :=
  match d with
  | r i => i + j
  | sr i => -(i+j)

def squareAction (d : DihedralGroup 4) (j : Fin 4) : Fin 4 :=
  vertex (motion d (position j))

theorem squareAction_mul (d e : DihedralGroup 4) (j : Fin 4) :
    squareAction (d*e) j = squareAction d (squareAction e j) := by
  have hv : ∀ i, position (vertex i) = i := by decide
  unfold squareAction
  rw [hv]
  cases d <;> cases e <;> simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,motion] <;>
    congr 1 <;> abel

theorem squareAction_faithful {d e : DihedralGroup 4}
    (h : squareAction d 0 = squareAction e 0) (h' : squareAction d 2 = squareAction e 2) : d = e := by
  revert d e
  decide +kernel

def adjacent (i j : Fin 4) : Prop :=
  ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1))

private instance (i j : Fin 4) : Decidable (adjacent i j) := by unfold adjacent;infer_instance

private theorem adjacent_iff (i j : Fin 4) :
    adjacent i j ↔ ∃ d : DihedralGroup 4, squareAction d 0 = i ∧ squareAction d 2 = j := by
  revert i j
  decide +kernel

variable {K : Type*} [Field K] [CharZero K]

theorem label_orbit {u w : K} (h : D4Orbit u w) (a b : K) :
    (∃ g : Gal(K/ℚ), g u = a ∧ g w = b) ↔
      ∃ d, ![u,-u,w,-w] (squareAction d 0) = a ∧ ![u,-u,w,-w] (squareAction d 2) = b := by
  rw [h a b]
  constructor
  · have H (i j : Fin 4) (ha : adjacent i j) (hi : ![u,-u,w,-w] i = a)
        (hj : ![u,-u,w,-w] j = b) : ∃ d, ![u,-u,w,-w] (squareAction d 0) = a ∧
        ![u,-u,w,-w] (squareAction d 2) = b := by
      obtain ⟨d,rfl,rfl⟩ := (adjacent_iff i j).mp ha
      exact ⟨d,hi,hj⟩
    rintro (⟨ha|ha,hb|hb⟩|⟨ha|ha,hb|hb⟩)
    · exact H 0 2 (by decide) ha.symm hb.symm
    · exact H 0 3 (by decide) ha.symm hb.symm
    · exact H 1 2 (by decide) ha.symm hb.symm
    · exact H 1 3 (by decide) ha.symm hb.symm
    · exact H 2 0 (by decide) ha.symm hb.symm
    · exact H 2 1 (by decide) ha.symm hb.symm
    · exact H 3 0 (by decide) ha.symm hb.symm
    · exact H 3 1 (by decide) ha.symm hb.symm
  · rintro ⟨d,rfl,rfl⟩
    have H := (adjacent_iff _ _).mpr ⟨d,rfl,rfl⟩
    rcases H with ⟨h₁|h₁,h₂|h₂⟩|⟨h₁|h₁,h₂|h₂⟩ <;> simp [h₁,h₂,Opposite]

theorem signed_action {u w : K} (h : D4Orbit u w) :
    ∀ d : DihedralGroup 4, ∃ g : Gal(K/ℚ), ∀ j, g (![u,-u,w,-w] j) =
      ![u,-u,w,-w] (squareAction d j) := by
  intro d
  obtain ⟨g,hu,hw⟩ := (label_orbit h _ _).mpr ⟨d,rfl,rfl⟩
  let op : Fin 4 → Fin 4 := ![1,0,3,2]
  have ho : ∀ i, ![u,-u,w,-w] (op i) = - ![u,-u,w,-w] i := by
    intro i; fin_cases i <;> simp [op]
  have hv : ∀ e, squareAction e 1 = op (squareAction e 0) ∧
      squareAction e 3 = op (squareAction e 2) := by unfold op; decide +kernel
  refine ⟨g,?_⟩
  intro i
  fin_cases i
  · exact hu
  · change g (-u) = ![u,-u,w,-w] (squareAction d 1)
    rw [map_neg,hu,(hv d).1,ho]
  · exact hw
  · change g (-w) = ![u,-u,w,-w] (squareAction d 3)
    rw [map_neg,hw,(hv d).2,ho]

end Matrices.Quartic
