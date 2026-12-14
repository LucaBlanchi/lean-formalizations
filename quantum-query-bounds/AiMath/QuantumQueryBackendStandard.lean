module

public import AiMath.QuantumQueryVendor.PaperLib.Computability.QuantumQuery.Grover
public import AiMath.QuantumQueryVendor.PaperLib.Computability.QuantumQuery.AdaptiveLasVegas

@[expose] public section

/-! Register growth in the capped-recovery backend changes only known workspace;
it does not change the standard Boolean query or add query calls. -/
namespace AiMath.Quantum

 theorem queryBackend_iter_std {D : Type*} [Fintype D] [Nonempty D]
    (d s : ℕ) : ∃ a : ℕ,
    _root_.QuantumQuery.iterQuery
      (_root_.QuantumQuery.extendQuery (_root_.QuantumQuery.stdBitQuery D) d) s =
      _root_.QuantumQuery.extendQuery (_root_.QuantumQuery.stdBitQuery D) a := by
  induction s with
  | zero => exact ⟨d,rfl⟩
  | succ s ih =>
    obtain ⟨a,ha⟩ := ih
    rw [_root_.QuantumQuery.iterQuery_succ,ha,
      _root_.QuantumQuery.extendQuery_extendQuery]
    exact ⟨_,rfl⟩

 theorem queryBackend_iter_bhmt {D : Type*} [Fintype D] [Nonempty D]
    (t s : ℕ) : ∃ a : ℕ,
    _root_.QuantumQuery.iterQuery
      (_root_.QuantumQuery.bhmtQuery (ι:=D) 1 t (fun b : Bool => if b then 1 else 0)) s =
      _root_.QuantumQuery.extendQuery (_root_.QuantumQuery.stdBitQuery D) a := by
  rw [_root_.QuantumQuery.bhmtQuery_eq_extendQuery_stdBitQuery]
  exact queryBackend_iter_std (1+t) s

#print axioms queryBackend_iter_std
#print axioms queryBackend_iter_bhmt
end AiMath.Quantum
