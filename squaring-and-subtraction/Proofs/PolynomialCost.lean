module

public import Proofs.TowerFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Linear cost for any fixed integer polynomial at a tower, with signs. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {R : Subring (ℕ → ℤ)}


open Polynomial

theorem poly_mem (hs : bounded ℕ ≤ R) (h : lift tower ∈ R) (p : ℤ[X]) :
    (fun t => p.eval (tower t : ℤ)) ∈ R := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact R.add_mem hp hq
  | monomial n a =>
    simp only [eval_monomial]
    have hc : (fun _ : ℕ => a) ∈ R := by
      exact hs ⟨a.natAbs,fun _ => le_rfl⟩
    have hm := R.mul_mem hc (R.pow_mem h n)
    simpa [show (fun t => a*(tower t : ℤ)^n) = (fun _ : ℕ => a) * (lift tower)^n by
      ext t;simp [lift]] using hm

theorem polynomial_cost (p : ℤ[X]) :
    ∃ C : ℕ, ∀ t : ℕ, length ((p.eval (tower t : ℤ)).natAbs) ≤ 3*t+C := by
  obtain ⟨R,hs,h⟩ := extend (initial (0 : ℕ → ℕ)) (fun t => t)
  have hc := poly_mem (R:=R) hs h.base p
  let z := fun t => p.eval (tower t : ℤ)
  obtain ⟨C,hC⟩ := h.cost [z] (by simpa [z])
  refine ⟨C,?_⟩
  intro t
  obtain ⟨s,hs,S,hS,_,hh⟩ := hC t
  exact (hS.get (hh z (by simp))).trans (by simpa using hs)

end AMC.Simulation
