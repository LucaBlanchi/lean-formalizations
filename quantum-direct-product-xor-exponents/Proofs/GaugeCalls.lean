module

public import Proofs.GaugeSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The three-port update and its three tested components. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers
open scoped Classical
variable {X A : Type} {k : ℕ}

def row (a : ℝ) : Vec Port := fun j => if j=0 then 1 else if j=1 then a else a^2

theorem read_row (a : ℝ) (u : Triple X) :
    readPort (row a) u = u 0+a • u 1+a^2 • u 2 := by
  ext x
  rw [readPort,Finset.sum_apply,three]
  norm_num [row]

theorem read_basis (j : Port) (u : Triple X) : readPort (basisVec j) u = u j := by
  simp [readPort,basisVec,ite_smul]

theorem test_row [Fintype X] (a : ℝ) (G : End X) (u : Triple X) :
    test (fun _ : Unit => row a) G u = norm2 (G (readPort (row a) u)) := by simp [test]

theorem test_all [Fintype X] (G : End X) (u : Triple X) :
    test basisVec G u = ∑ j,norm2 (G (u j)) := by simp [test,read_basis]

theorem site_phase {T : Action X} {g : Vec X} (h : ∀ u x,T u 0 x = g x*u 0 x)
    (i : Fin k) (v : Triple (Word X k)) (x : Word X k) :
    site T i v 0 x = g (x i)*v 0 x := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨⟨a,w⟩,rfl⟩ := (consWords X k).surjective x
    cases i using Fin.cases with
    | zero =>
      change block (backward X k) T v 0 ((backward X k) (w,a)) = _
      rw [block_eq,h];simp [consWords,backward]
    | succ i =>
      change block (consWords X k) (site T i) v 0 (consWords X k (a,w)) = _
      rw [block_eq,ih];simp [consWords]

theorem mix_add (a : ℝ) (u v : Triple X) (j : Port) :
    mix a (u+v) j = mix a u j+mix a v j := by
  by_cases h : j=0
  · simp [mix,h]
  by_cases h' : j=1 <;>simp [mix,h,h',smul_add]
  abel

variable [Fintype X] {enc : X → Cube A} {F : Vec X} {D : ℝ}
namespace Witness
variable (W : Witness enc F D) (a e : ℝ) (i : A)

def call : Action X where
  toFun u j := W.step i e (u j) (mix a u j)
  map_add' u v := by
    funext j
    simp only [step,mix_add,Pi.add_apply,map_add,smul_add]
    abel
  map_smul' c u := by
    funext j
    simp only [step,mix_scale,Pi.smul_apply,map_smul,←smul_add,RingHom.id_apply,smul_comm (e^2) c]

theorem call_zero (u : Triple X) (x : X) :
    W.call a e i u 0 x = phase (enc x) (some i) * u 0 x := by
  simp [call,step,mix,query]

theorem call_row {b : ℝ} (hb : b^2=a^2) (u : Triple X) :
    readPort (row b) (W.call a e i u) =
      query enc i (readPort (row b) u + (b*e^2) • W.M i (readPort (row b) u)) := by
  rw [read_row,read_row]
  norm_num [call,step,mix,map_smul,map_add]
  ext x;simp
  rw [←hb]
  ring

theorem call_contract {b t r : ℝ} {G : End X} (hb : b^2=a^2) (ht : b*e^2=t)
    (h : ∀ v,norm2 (G (query enc i (v+t • W.M i v))) ≤ r*norm2 (G v)) :
    contract (fun _ : Unit => row b) G r (W.call a e i) := by
  intro u
  rw [test_row,test_row,W.call_row a e i hb,ht]
  exact h _

theorem full_contract {r : ℝ}
    (h : ∀ u : Triple X,(∑ j,norm2 (W.gauge 0 e (W.step i e (u j) (mix a u j)))) ≤
      r * ∑ j,norm2 (W.gauge 0 e (u j))) :
    contract basisVec (W.gauge 0 e) r (W.call a e i) := by
  intro u;rw [test_all,test_all];exact h _

end Witness
end DirectProduct.Bend
