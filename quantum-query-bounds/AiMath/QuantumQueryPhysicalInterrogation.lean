module

public import AiMath.QuantumQueryPhysicalPhase

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

/-- Controlled index preparation, a single canonical bit query and uncomputation
implement one phase query on the ancillary register in a physical circuit. -/
theorem PhysicalBitCircuit.phase_step {n m q : ℕ}
    (v : Cube n → Fin m → ℂ)
    (h : PhysicalBitCircuit n m q (fun x => phaseLift (n := n) (v x)))
    (schedule : Fin m → Option (Fin n)) :
    PhysicalBitCircuit n m (q+1)
      (fun x => phaseLift (n := n) (fun a => (optionPhase (schedule a) x : ℂ)*v x a)) := by
  have h1 := PhysicalBitCircuit.mix (routeMatrix schedule) (routeMatrix_unitary schedule) h
  have h2 := PhysicalBitCircuit.query h1
  have h3 := PhysicalBitCircuit.mix (routeMatrix schedule) (routeMatrix_unitary schedule) h2
  rwa [phaseKickback_identity] at h3

/-- Prefix amplitudes of an explicitly scheduled phase-query algorithm. -/
noncomputable def scheduledAncilla {n m : ℕ}
    (schedule : ℕ → Fin m → Option (Fin n)) (v : Fin m → ℂ)
    (r : ℕ) (x : Cube n) (a : Fin m) : ℂ :=
  (∏ k ∈ Finset.range r,(optionPhase (schedule k a) x : ℂ))*v a

/-- A scheduled phase-query algorithm is realized by normalized, unitary,
canonical bit-oracle circuits with exactly the same number of oracle calls. -/
theorem scheduledAncilla_physical {n m : ℕ}
    (schedule : ℕ → Fin m → Option (Fin n)) (v : Fin m → ℂ)
    (hv : (∑ a,Complex.normSq (v a))=1) (r : ℕ) :
    PhysicalBitCircuit n m r (fun x => phaseLift (n := n) (scheduledAncilla schedule v r x)) := by
  induction r with
  | zero =>
    have he : (fun x => phaseLift (n := n) (scheduledAncilla schedule v 0 x)) =
        (fun _ : Cube n => phaseLift (n := n) v) := by
      funext x
      congr 1
      funext a
      simp [scheduledAncilla]
    rw [he]
    exact PhysicalBitCircuit.initial (phaseLift (n := n) v) ((phaseLift_normSq v).trans hv)
  | succ r ih =>
    have hh := PhysicalBitCircuit.phase_step (n := n) (m := m) (q := r)
      (scheduledAncilla schedule v r) ih (schedule r)
    have he : (fun x => phaseLift
        (fun a => (optionPhase (schedule r a) x : ℂ)*scheduledAncilla schedule v r x a)) =
        (fun x => phaseLift (n := n) (scheduledAncilla schedule v (r+1) x)) := by
      funext x
      congr 1
      funext a
      simp only [scheduledAncilla,Finset.prod_range_succ]
      ring
    rwa [he] at hh

#print axioms scheduledAncilla_physical
end AiMath.Quantum
