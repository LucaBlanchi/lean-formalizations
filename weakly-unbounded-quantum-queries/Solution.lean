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

/-- Equality as models preserves every achievable expected sign, hence all budgets. -/
theorem complex_models (A : Type) (D : ℕ) :
    complexStandard A = standard A ∧ complexParallel A = oneBatch A ∧
    dimension D A ≤ complexDimension D A ∧ complexDimension D A ≤ dimension (2*D) A := by
  exact ⟨standard_transport _,parallel_transport _,dimension_complex _ _,dimension_real _ _⟩

/-- The finite dimension estimate uses the original complex dimension. -/
theorem complex_simulation {A : Type} {q D : ℕ} {p : Signal A}
    (h : complexDimension D A (q+1) p) :
    complexParallel A (q+1) (fun x => p x / Real.sqrt D^q) := by
  rw [parallel_transport,oneBatch_iff]
  exact complex_transfer h

/-- One fixed oracle layout on the bare address and answer register. -/
theorem register_compilation (A : Type) [Fintype A] {D : ℕ} (hD : 2*Fintype.card A ≤ D) :
    pureRegister A ≤ complexRegister A ∧ complexRegister A ≤ complexDimension D A := by
  exact ⟨pure_compile _,pure_relax hD⟩

/-- Includes both endpoints and every intermediate model. -/
theorem complex_sharp_space {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, 2*n ≤ D n)
    (hl : Tendsto (fun n => logb 2 (D n)/logb 2 n) atTop (𝓝 1)) :
    let limit := fun M : ∀ n : ℕ, Model (Fin n) =>
      Tendsto (fun n : ℕ => comparison (M n)/logb 2 n) atTop (𝓝 (1/2))
    limit (fun n => complexRegister (Fin n)) ∧
    limit (fun n => complexDimension (D n) (Fin n)) ∧
    ∀ M : ∀ n : ℕ, Model (Fin n), (∀ᶠ n in atTop, complexRegister (Fin n) ≤ M n) →
      (∀ᶠ n in atTop, M n ≤ complexDimension (D n) (Fin n)) → limit M := by
  have h : ∀ᶠ n in atTop, complexRegister (Fin n) ≤ complexDimension (D n) (Fin n) :=
    hD.mono fun n hn => pure_relax (by rwa [Fintype.card_fin])
  exact ⟨complex_interval_limit hD hl _ (Eventually.of_forall fun _ => le_rfl) h,
    complex_interval_limit hD hl _ h (Eventually.of_forall fun _ => le_rfl),
    complex_interval_limit hD hl⟩

/-- For Walsh tables, even arbitrary-depth separated batches lose at least N^(q−1).
When q = 2(k+1), unrestricted parallel branches need only lose N^k. -/
theorem fixed_partition {q d : ℕ} (hq : 2 ≤ q) (hd : 2*q < 2^d) :
    let V := Cube (Fin d)
    let A := Fin q × V
    let N := (2:ℝ)^d
    ∃ (g : Signal A) (s : (Fin q → V) → Bit),
      (∀ x, g x = (∑ z : Fin q → V, sign (s z) * ∏ i, sign (x (i,z i))) /
        Real.sqrt N^(q+1)) ∧
      complexStandard (A ⊕ A) q (twoCopies g) ∧
      (∀ r b, 0 < b → fixedPartition A r (fun x => twoCopies g x / b) → N^(q-1) ≤ b) ∧
      Real.sqrt (2*q*N)^(q-1) < N^(q-1) ∧
      (∀ k : ℕ, q = k+1+(k+1) →
        complexParallel (A ⊕ A) q (fun x => twoCopies g x / N^k)) := by
  let L := dots (Fin d)
  have hc : (Fintype.card (Cube (Fin d)) : ℝ) = 2^d := by simp
  refine ⟨Partition.chainValue L q,Partition.weightSign L q 0,?_,?_,?_,?_,?_⟩
  · intro x
    rw [Partition.chain_expansion,hc]
  · rw [standard_transport]
    exact Partition.chain_adaptive L
  · intro r b hb h
    rw [← hc]
    exact Partition.chain_loss L (by omega) hb h
  · have h : (2:ℝ)*q < 2^d := by exact_mod_cast hd
    apply pow_lt_pow_left₀ _ (Real.sqrt_nonneg _) (by omega)
    rw [Real.sqrt_lt (by positivity) (by positivity),sq]
    exact mul_lt_mul_of_pos_right h (by positivity)
  · intro k hk
    subst q
    rw [parallel_transport,← hc]
    exact Partition.chain_parallel L k

/-- A fixed unitary acting on the answer diagonalizes every bit oracle. -/
theorem answer_basis (A : Type) [Fintype A] :
    ∃ U : UnitaryGate (Bool × A), (∀ u, U.act (U.act u) = u) ∧
      ∀ x u, U.act (bitOracle x u) =
        fun i => (address x (fixedAddress i) : ℂ) * U.act u i := by
  exact ⟨answerBasis A,basis_involution,basis_action⟩

/-- Decomposition into the two eigenspaces and the exact binary outcome law. -/
theorem projective_law {W : Type} [Fintype W] (M : UnitaryGate W)
    (hm : ∀ u, M.act (M.act u) = u) (u : W → ℂ) (hu : overlap u u = 1) :
    outcome M u 0 + outcome M u 1 = u ∧
    ∀ b, M.act (outcome M u b) = (sign b : ℂ) • outcome M u b ∧
      overlap (outcome M u b) (outcome M u b) =
        (1 + sign b * overlap u (M.act u)) / 2 := by
  exact ⟨outcome_sum _ _,fun b => ⟨outcome_eigen M hm u b,outcome_probability M u hu b⟩⟩

/-- The unrestricted equivalences use actual address and answer coordinates. -/
theorem physical_models (A : Type) [Fintype A] [Nonempty A] :
    layoutAdaptive A = standard A ∧ layoutParallel A = oneBatch A := by
  exact ⟨layout_standard _,layout_batch _⟩

/-- The full layout dimension counts all work, answer and address coordinates. -/
theorem physical_sharp_space {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, 2*n ≤ D n)
    (hl : Tendsto (fun n => logb 2 (D n)/logb 2 n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => comparison (layoutPure (D n) (Fin n))/logb 2 n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n : ℕ => comparison (Mix (layoutPure (D n) (Fin n)))/logb 2 n)
      atTop (𝓝 (1/2)) := by
  have h : ∀ᶠ n in atTop, layoutPure (D n) (Fin n) ≤ Mix (layoutPure (D n) (Fin n)) :=
    Eventually.of_forall fun _ _ _ a => Mix.pure a
  exact ⟨layout_interval_limit hD hl _ (Eventually.of_forall fun _ => le_rfl) h,
    layout_interval_limit hD hl _ h (Eventually.of_forall fun _ => le_rfl)⟩

/-- For a linear number of free tables, the continuous ratio curve after Theorem 3. -/
theorem tradeoff_curve {t : ℝ} (ht : 0 ≤ t) :
    let r := fun d : ℕ => ⌊t*d⌋₊
    let f := fun d : ℕ => Window.indexed d (r d) (d^2-r d)
    (∀ᶠ d : ℕ in atTop, r d ≤ d^2 ∧
      Fintype.card (Window.Addr (r d) (d^2-r d) (Cube (Fin d))) = 2*d^2*2^d) ∧
    Tendsto (fun d : ℕ => cost (complexParallel _) (f d) /
      cost (complexStandard _) (f d)) atTop (𝓝 (2+t/2)) ∧
    Tendsto (fun d : ℕ => cost (classical _) (f d) /
      cost (complexStandard _) (f d) / logb 2 (2*(d:ℝ)^2*2^d)) atTop (𝓝 1) := by
  constructor
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with d hd
    have h := Window.split_count ht hd
    refine ⟨h,?_⟩
    simp only [Window.Addr,Window.Lab,Window.Seq,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_fin,vector_card]
    congr 1
    unfold Window.freeCount at h
    omega
  simp_rw [standard_transport,parallel_transport]
  exact Window.curve_limit ht

/-- The simulation retains the query count and rescales the entire mean signal. -/
theorem same_depth {A : Type} [Fintype A] {q : ℕ} {p : Signal A} (h : standard A q p) :
    oneBatch A q (fun x => p x / ((Fintype.card A:ℝ)+1)^q) := by
  rw [standard_iff] at h
  rw [oneBatch_iff]
  exact to_batch h

/-- Each component of a mixture can independently stop below the budget. -/
theorem variable_depth {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, 2*n ≤ D n)
    (hl : Tendsto (fun n => logb 2 (D n)/logb 2 n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => comparison (Mix (fun q p => ∃ k ≤ q, layoutPure (D n) (Fin n) k p))
      / logb 2 n) atTop (𝓝 (1/2)) := by
  refine space_limit (D:=fun n => 2*D n) (hD.mono fun n h => by omega)
    (doubled_log hD hl) _ ?_ ?_
  · filter_upwards [hD] with n hn
    intro q p hp
    exact Mix.pure ⟨q, le_rfl, layout_lower (by rwa [Fintype.card_fin]) q p hp⟩
  · refine Eventually.of_forall fun n q p hp => dimension_real _ _ q p ?_
    refine Mix.map hp ?_
    rintro u ⟨k,hk,h⟩
    have hu := layout_relax (D n) (Fin n) k u (.pure h)
    refine Mix.map hu ?_
    rintro v ⟨W,inst,hw,w,M,hwrun,hm,rfl⟩
    refine .pure ⟨W,inst,hw,w,M,?_,hm,rfl⟩
    clear hp hu h
    induction hk with
    | refl => exact hwrun
    | step _ ih => simpa [address] using ih.query (fun _ => none) trivial

end WeakQueries
