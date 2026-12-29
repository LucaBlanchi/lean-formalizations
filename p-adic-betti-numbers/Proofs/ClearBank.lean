module

public import Proofs.Clear

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine

variable {p : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def Trim (p : ℕ) : Slot p → Type
  | .inl (.inl _) => Unit
  | .inl (.inr i) => Letters.Small (script p i.1.val false)
  | .inr _ => Letters.Small (script p 1 true)

instance trim_fintype (i : Slot p) : Fintype (Trim p i) := by
  rcases i with ((g|j)|e) <;> simp only [Trim] <;> infer_instance

abbrev Vars (p : ℕ) := Σ i : Slot p, Trim p i

def sub (p : ℕ) : (i : Slot p) → Set (Expr (Trim p i) (Tokens p))
  | .inl (.inl i) => gateRows i
  | .inl (.inr i) => (letters p false).cleared (script p i.1.val false)
  | .inr _ => (letters p true).cleared (script p 1 true)

def clean (p : ℕ) : Set (Expr (Vars p) (Tokens p)) := Expr.stack (sub p)

instance finite_clean (p : ℕ) : Finite (clean p) := by
  apply Set.finite_coe_iff.mpr
  apply Expr.finite_stack
  rintro ((i|j)|e)
  · exact (Set.finite_singleton _).insert _
  · exact (Letters.finite_rows _ _).image _
  · exact (Letters.finite_rows _ _).image _

lemma clean_zero (f : Vars p → K) : f ∈ Expr.sol (clean p) (fun _ => (1:Module.End K K)) := by
  rw [clean,Expr.stack_iff]
  rintro ((i|j)|e)
  · change ∀ x ∈ gateRows i, Expr.eval _ _ x = _
    simp [gateRows,Letters.diff,Expr.eval]
  · exact Letters.zero_augmentation _ _ _
  · exact Letters.zero_augmentation _ _ _

lemma clean_rank [Module.Finite K V] (A : Tokens p → Module.End K V) :
    Module.finrank K (Expr.sol (clean p) A) = Module.finrank K (Expr.sol (system p) A) := by
  rw [clean,system,Expr.stack_rank,Expr.stack_rank]
  apply Finset.sum_congr rfl
  rintro ((i|j)|e) _
  · rfl
  · exact (Letters.clearEquiv (letters p false) (script p j.1.val false) A).finrank_eq.symm
  · exact (Letters.clearEquiv (letters p true) (script p 1 true) A).finrank_eq.symm

end PadicBetti.Covers
