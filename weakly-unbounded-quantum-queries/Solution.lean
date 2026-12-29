module

public import Proofs

/-! Classical versus adaptive and parallel quantum query cost at small bias. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Real Filter Topology

theorem measurement_equivalence (A : Type) :
    standard A = adaptive A ∧ oneBatch A = parallel A := by
  exact ⟨standard_iff A,oneBatch_iff A⟩

theorem attainable {A : Type} [Fintype A] (f : Cube A → Bit) :
    (∃ q b, feasible (classical A) f q b) ∧ (∃ q b, feasible (standard A) f q b) ∧
    (∃ q b, feasible (oneBatch A) f q b) ∧
    (nonconstant f → 1 ≤ cost (standard A) f ∧ 1 ≤ cost (oneBatch A) f) := by
  rw [standard_iff,oneBatch_iff]
  exact ⟨classical_admits _,adaptive_admits _,parallel_admits _,fun h =>
    ⟨positive_cost h (.inl rfl),positive_cost h (.inr rfl)⟩⟩

theorem classical_upper {A : Type} [Fintype A] (f : Cube A → Bit) :
    cost (classical A) f ≤ (2+logb 2 ((Fintype.card A:ℝ)+1))*cost (standard A) f ∧
    cost (classical A) f ≤ (2+logb 2 ((Fintype.card A:ℝ)+1)/2)*cost (oneBatch A) f := by
  rw [standard_iff,oneBatch_iff]
  exact ⟨adaptive_upper f,parallel_upper f⟩

theorem finite_family {d n : ℕ} (hd : 2 ≤ d) (hn : 4*d^2*2^d ≤ n) :
    ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
      2*(d:ℝ)^2*d ≤ cost (classical (Fin n)) f ∧
      cost (standard (Fin n)) f ≤ 2*(d:ℝ)^2+9*d ∧
      cost (oneBatch (Fin n)) f ≤ 4*(d:ℝ)^2+8*d := by
  rw [standard_iff,oneBatch_iff]
  exact family hd hn

theorem joint_separation {n : ℕ} (hn : 3200 ≤ n) :
    ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
      logb 2 n - 15 - 2*logb 2 (logb 2 n) ≤ cost (classical (Fin n)) f / cost (standard (Fin n)) f ∧
      (logb 2 n - 15 - 2*logb 2 (logb 2 n))/2 ≤
        cost (classical (Fin n)) f / cost (oneBatch (Fin n)) f := by
  rw [standard_iff,oneBatch_iff]
  exact joint hn

theorem sharp_ratios :
    Tendsto (fun n : ℕ => peak standard n/logb 2 n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => peak oneBatch n/logb 2 n) atTop (𝓝 (1/2)) := by
  rw [show standard = adaptive from funext standard_iff,show oneBatch = parallel from funext oneBatch_iff]
  exact ratio_limit

theorem classical_obstruction (K : ℝ) :
    ∃ n : ℕ, ∃ f : Cube (Fin n) → Bit,
      nonconstant f ∧ K*cost (standard (Fin n)) f < cost (classical (Fin n)) f := by
  simp_rw [standard_iff]
  exact no_constant K

theorem parallel_simulation {A : Type} [Fintype A] (f : Cube A → Bit) :
    cost (oneBatch A) f ≤ (1+logb 2 ((Fintype.card A:ℝ)+1))*cost (standard A) f := by
  rw [standard_iff,oneBatch_iff]
  exact batch_upper _

theorem adaptive_gap (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∃ f : Cube (Fin n) → Bit, nonconstant f ∧
        (1/2-ε)*logb 2 n ≤ cost (oneBatch (Fin n)) f / cost (standard (Fin n)) f) ∧
      (∀ f : Cube (Fin n) → Bit, nonconstant f →
        cost (oneBatch (Fin n)) f / cost (standard (Fin n)) f ≤ (1+ε)*logb 2 n) := by
  simp_rw [standard_iff,oneBatch_iff]
  exact free_asymptotic ε hε

theorem bounded_simulation {A : Type} {q D : ℕ} {p : Signal A} (h : dimension D A (q+1) p) :
    oneBatch A (q+1) (fun x => p x / Real.sqrt D^q) := by
  rw [oneBatch_iff]
  exact space_transfer h

theorem register_attainable {A : Type} [Fintype A] [Nonempty A] {D : ℕ}
    (hD : 2*Fintype.card A ≤ D) (f : Cube A → Bit) :
    (∃ q b, feasible (pureRegister A) f q b) ∧ (∃ q b, feasible (dimension D A) f q b) := by
  obtain ⟨q,b,h⟩ := pure_admits f
  exact ⟨⟨q,b,h⟩,⟨q,b,h.incl (register_dimension hD)⟩⟩

theorem sharp_space {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, 2*n ≤ D n)
    (hl : Tendsto (fun n => logb 2 (D n)/logb 2 n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => comparison (dimension (D n) (Fin n))/logb 2 n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n : ℕ => comparison (pureRegister (Fin n))/logb 2 n) atTop (𝓝 (1/2)) := by
  have h : ∀ᶠ n in atTop, pureRegister (Fin n) ≤ dimension (D n) (Fin n) :=
    hD.mono fun n hn => register_dimension (by rwa [Fintype.card_fin])
  exact ⟨space_limit hD hl (fun n => dimension (D n) (Fin n)) h (Eventually.of_forall fun _ => le_rfl),
    space_limit hD hl (fun n => pureRegister (Fin n)) (Eventually.of_forall fun _ => le_rfl) h⟩

theorem tradeoffs {d r s : ℕ} (hd : 10 ≤ d) (hk : r+s=d^2) :
    let f := Window.indexed d r s
    let k := (d:ℝ)^2
    k*d ≤ cost (classical _) f ∧ cost (classical _) f ≤ k*d+2*k+8*d ∧
    k-1 ≤ cost (standard _) f ∧ cost (standard _) f ≤ k+9*d ∧
    2*s+r*(d:ℝ)/2-1 ≤ cost (oneBatch _) f ∧ cost (oneBatch _) f ≤ 2*k+r*(d:ℝ)/2+8*d := by
  rw [standard_iff,oneBatch_iff]
  exact Window.interpolate hd hk

end WeakQueries
