module

public import Proofs.Markings

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine

variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

def single (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    (Unit → V) ≃ₗ[K] V where
  toFun f := f ()
  invFun v _ := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gateRows (i : Fin (p^4)) : Set (Expr Unit (Tokens p)) :=
  {Letters.diff (letters p false).horiz (.atom ()),Letters.diff (low i) (.atom ())}

theorem gate_rank (M r : ℕ) (b w u v : ℤ_[p]) (i : Fin (p^4)) :
    Module.finrank K (Expr.sol (gateRows i) (actions K M r b w u v)) =
      Module.finrank K (gate p M K (if i.val < r then p else 1)) := by
  apply rank_eq (single K _)
  intro f
  change (∀ e ∈ gateRows i, Expr.eval _ _ e = 0) ↔ f () ∈ gate _ _ _ _
  simp [gateRows,Letters.diff,Expr.eval,horizontal,low_action,gate]

abbrev Slot (p : ℕ) := (Fin (p^4) ⊕ (Σ j : Fin p, Fin j.val)) ⊕ Unit

def Fields (p : ℕ) : Slot p → Type
  | .inl (.inl _) => Unit
  | .inl (.inr i) => Letters.Inputs (script p i.1.val false)
  | .inr _ => Letters.Inputs (script p 1 true)

instance fields_fintype (i : Slot p) : Fintype (Fields p i) := by
  rcases i with ((g|j)|e) <;> simp only [Fields] <;> infer_instance

abbrev Variables (p : ℕ) := Σ i : Slot p, Fields p i

def each (p : ℕ) : (i : Slot p) → Set (Expr (Fields p i) (Tokens p))
  | .inl (.inl i) => gateRows i
  | .inl (.inr i) => (letters p false).rows (script p i.1.val false)
  | .inr _ => (letters p true).rows (script p 1 true)

/-- The single finite system of the affine case. No level, coefficient
field, target value or set of characteristics enters its definition. -/
def system (p : ℕ) : Set (Expr (Variables p) (Tokens p)) := Expr.stack (each p)

theorem system_finite (p : ℕ) : (system p).Finite := by
  apply Expr.finite_stack
  rintro ((i|j)|e)
  · exact (Set.finite_singleton _).insert _
  · exact Letters.finite_rows _ _
  · exact Letters.finite_rows _ _

theorem system_rank (M r : ℕ) (b w u v : ℤ_[p]) :
    Module.finrank K (Expr.sol (system p) (actions K M r b w u v)) = total K r b w u v M := by
  rw [system,Expr.stack_rank,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  rw [total,gates,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  simp only [Fintype.sum_unique]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_
  · apply Finset.sum_congr rfl
    intro i _
    exact gate_rank M r b w u v i
  · apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ∑ _ : Fin j.val, nullity j.val false K b b b M := by
        apply Finset.sum_congr rfl
        intro i _
        exact block_rank M r j.val false b w u v
      _ = _ := by simp
  · exact block_rank M r 1 true b w u v

def unwrap (p M : ℕ) (K : Type) [Field K] : (G p M → K) ≃ₗ[K] Grid p M K where
  toFun f x y := f ⟨x,y⟩
  invFun f g := f g.x g.y
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regular_rank (M r : ℕ) (b w u v : ℤ_[p]) :
    Module.finrank K (Expr.sol (system p)
      (Expr.trans K ((Target.red M) ∘ marking r b w u v))) = total K r b w u v M := by
  rw [Expr.rank_equiv _ (actions K M r b w u v) (unwrap p M K) (by intros; rfl),system_rank]

end PadicBetti.Covers
