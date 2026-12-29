module

public import Proofs.WindowSchur
public import Proofs.WindowRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The remaining labels have a flat target after the free prefix has been fixed. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} (L : Form V)


abbrev Free (r : ℕ) (V : Type) := Mask (Fin r) V
abbrev Late (s : ℕ) (V : Type) := Pair (Fin s) V

def sample (a : Fin r → V) (x : Late s V) (b : Free r V) : Cube (Addr r s V) :=
  fun i => Sum.elim (fun t => L.dot (Sum.elim (Sum.elim a x.1) x.2 t) i.2)
    (fun j => b j i.2) i.1

theorem sample_answer (a : Fin r → V) (x : Late s V) (b : Free r V) :
    sign (fn L (sample L a x b)) =
    tri L (later a) x * sign ((masks (Fin r) V).dot (toggle (acc a)) b) := by
  rw [answer (a:=Sum.elim (Sum.elim a x.1) x.2) (fun _ _ => rfl),evaluate,sign_add,
    mul_comm,toggle_dot]
  congr 1
  unfold tri
  exact congrArg sign (sum_congr rfl fun _ _ => L.symm _ _)

def atom (z : Late s V) (m : Free r V) (x : Late s V) (b : Free r V) :=
  chi L z x * sign ((masks (Fin r) V).dot m b)

theorem read_one (p : Option (Addr r s V)) (z : Late s V) (m : Free r V) :
    ∃ (y : Late s V) (u : Free r V), used y + mass u ≤ used z + mass m + 1 ∧
      ∀ a x b, address (sample L a x b) p * atom L z m x b =
        address (sample L a 0 0) p * atom L y u x b := by
  cases p with
  | none => exact ⟨z,m,by omega,by simp [address]⟩
  | some p =>
    rcases p with ⟨(((i|i)|i)|i),t⟩
    · exact ⟨z,m,by omega,fun _ _ _ => rfl⟩
    · refine ⟨(Pi.single i t+z.1,z.2),m,?_,fun a x b => ?_⟩
      · unfold used;dsimp;have := grow z.1 i t;omega
      change sign (L.dot (x.1 i) t) * _ = sign (L.dot 0 t) * _
      rw [atom,atom,chi,chi,Form.add,L.single,L.symm t,L.zero,sign_zero,one_mul,sign_add]
      ring
    · refine ⟨(z.1,Pi.single i t+z.2),m,?_,fun a x b => ?_⟩
      · unfold used;dsimp;have := grow z.2 i t;omega
      change sign (L.dot (x.2 i) t) * _ = sign (L.dot 0 t) * _
      rw [atom,atom,chi,chi,Form.add,L.single,L.symm t,L.zero,sign_zero,one_mul,sign_add]
      ring
    · refine ⟨z,Pi.single i (Pi.single t 1)+m,by have := update m i t;omega,fun a x b => ?_⟩
      change sign (b i t)*_ = sign 0*_
      rw [atom,atom,Form.add,masks,Form.single,dots,Form.single]
      simp only [bitForm,one_mul,sign_add,sign_zero]
      ring

theorem read_path (p : Path (Addr r s V) q) :
    ∃ (z : Late s V) (m : Free r V), used z + mass m ≤ q ∧
      ∀ a x b, phase p (sample L a x b) = phase p (sample L a 0 0)*atom L z m x b := by
  induction q with
  | zero => exact ⟨0,0,by simp [used,mass,size],by simp [phase,atom]⟩
  | succ q ih =>
    obtain ⟨z,m,hz,he⟩ := ih (fun i => p i.succ)
    obtain ⟨y,u,hy,hu⟩ := read_one L (p 0) z m
    refine ⟨y,u,by omega,fun a x b => ?_⟩
    rw [phase_split,he,mul_left_comm,hu,phase_split (sample L a 0 0) p]
    ring

end WeakQueries.Window
