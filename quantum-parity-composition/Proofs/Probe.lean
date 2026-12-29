module
public import Proofs.And
public import Proofs.FCBDefinitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Contractions acting on the auxiliary register, controlled by query sectors. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q t : ℕ}


namespace Probe

def sector (P : Oracle A W) : Option A → Op W
  | none => LinearMap.id - ∑ i, P.part i
  | some i => P.part i

theorem decompose (P : Oracle A W) (v : Vec W) :
    ∑ i, sector P i v = v := by simp [Fintype.sum_option,sector,LinearMap.sum_apply]

theorem sector_step (P : Oracle A W) (x : Cube A) (v : Vec W) :
    ∑ i, letter x i • sector P i v = P.step x v := by
  simp only [Fintype.sum_option,sector,letter,one_smul,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.sum_apply,Oracle.step,sub_smul,sum_sub_distrib]
  abel

theorem orth (P : Oracle A W) (i j : Option A) (h : i ≠ j) (u v : Vec W) :
    inner (sector P i u) (sector P j v) = 0 := by
  have z (i : A) (u v : Vec W) : inner (sector P (.some i) u) (sector P none v) = 0 := by
    rw [sector,sector,P.adj,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply,
      map_sub,map_sum,sum_eq_single i,P.idem,sub_self,zero_right]
    · intro j _ hj; exact P.disjoint i j hj.symm _
    simp
  cases i with
  | none => cases j with
    | none => contradiction
    | some j => rw [symm,z]
  | some i => cases j with
    | none => exact z i u v
    | some j => rw [sector,sector,P.adj,P.disjoint i j (by simpa using h),zero_right]

def energy (y : H → Vec W) := ∑ h, inner (y h) (y h)
def col (y : H → Vec W) (j : W) : Vec H := fun h => y h j

theorem column_energy (y : H → Vec W) : energy y = ∑ j, inner (col y j) (col y j) :=
  sum_comm

def layer (D : Op H) (y : H → Vec W) (h : H) (j : W) := D (col y j) h

theorem layer_le (D : Op H) (hc : ∀ v, inner (D v) (D v) ≤ inner v v) (y : H → Vec W) :
    energy (layer D y) ≤ energy y := by
  rw [column_energy,column_energy]
  exact sum_le_sum fun j _ => hc _

omit [Fintype W] in
theorem layer_eq (D : Op H) (y : H → Vec W) (h : H) :
    layer D y h = ∑ z, D (basis z) h • y z := by
  ext j
  have e : col y j = ∑ z, y z j • basis z := by ext; simp [col,Finset.sum_apply,basis]
  rw [layer,e,map_sum]
  simp [Finset.sum_apply,mul_comm]

def control (P : Oracle A W) (D : Option A → Op H) (y : H → Vec W) (h : H) :=
  ∑ i, sector P i (layer (D i) y h)

theorem blocks (P : Oracle A W) (y : Option A → H → Vec W) :
    energy (fun h => ∑ i, sector P i (y i h)) =
      ∑ i, energy (fun h => sector P i (y i h)) := by
  unfold energy
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i h => inner (sector P i (y i h)) (sector P i (y i h)))]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_left]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_right,sum_eq_single i]
  · intro j _ hj;exact orth P i j hj.symm _ _
  simp

theorem control_le (P : Oracle A W) {D : Option A → Op H} (hc : contractive D)
    (y : H → Vec W) : energy (control P D y) ≤ energy y := by
  have he := blocks P (fun _ => y)
  simp only [decompose] at he
  unfold control
  rw [blocks P (fun i => layer (D i) y)]
  refine le_trans (sum_le_sum fun i _ => ?_) he.ge
  have e : (fun h => sector P i (layer (D i) y h)) = layer (D i) (fun h => sector P i (y h)) := by
    funext h
    rw [layer_eq,layer_eq,map_sum];simp
  rw [e]
  exact layer_le _ (hc i) _

end Probe
end ParityComposition
