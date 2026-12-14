module

public import AiMath

public section

open AiMath.Quantum OdlyzkoPoonen Filter Topology
namespace Quantum
open Matrix Cslib Cslib.Quantum PaperLib.QueryComplexity

private theorem exact_readout {n T : ℕ} (f : Cube n→Bool)
    (h : ReadoutComputableInMod 2 f T) : 0 ∈ quantumFeasibleErrors n T f := by
  classical
  obtain ⟨W,hW,A,hA⟩ := h
  let j := agzWorkspaceEmbedding n W
  let ψ : Cube n→QueryWorkspace n (Fintype.card W+1)→ℂ :=
    fun x=>(AiMath.QuantumAGZCompat.extendByZero j (A.finalState x)).ofLp
  have hψ : PhysicalBitCircuit n (Fintype.card W+1) T ψ :=
    agz_runValue_physical W A.unitary A.init A.norm_init T
  let out : QueryWorkspace n (Fintype.card W+1)→Bool := Function.extend j A.readout (fun _=>false)
  apply quantum_exact_feasible_of_readout (Nat.succ_pos _) ψ hψ out f
  intro x p hwrong
  by_cases hp : p∈Set.range j
  · obtain ⟨a,rfl⟩ := hp
    change (AiMath.QuantumAGZCompat.extendByZero j (A.finalState x)).ofLp (j a)=0
    rw [agz_extend_apply_emb]
    apply hA x a
    have ho : out (j a)=A.readout a := j.injective.extend_apply A.readout (fun _=>false) a
    rwa [ho] at hwrong
  · exact AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hp (A.finalState x)


/-- Theorem 1. Uniformity includes arbitrarily small positive error. -/
theorem uniform_threshold {ε₀ : ℝ} (hε₀pos : 0<ε₀) (hε₀ : ε₀<1/10) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0<ε → ε≤ε₀ →
      (n:ℝ)/2+a*min (n:ℝ) (Real.sqrt ((n:ℝ)*Real.log (1/ε)))≤
          (quantumThreshold n ε:ℝ) ∧
      (quantumThreshold n ε:ℝ)≤
        (n:ℝ)/2+2*min (n:ℝ) (Real.sqrt ((n:ℝ)*Real.log (1/ε))) := by
  exact quantumThreshold_uniform hε₀pos hε₀

/-- Theorem 2. Finite upper bound for simultaneous queries. -/
theorem parallel_upper (n q : ℕ) :
    worstParallelError n q≤min (1/2:ℝ) (binomialTail n q/(2*(1-binomialTail n q))) := by
  exact theorem2_parallel_upper n q

/-- Theorem 2. Worst-function parallel asymptotic. -/
theorem parallel_limit (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => binomialTail n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => worstParallelError n (q n)/(binomialTail n (q n)/2)) atTop (𝓝 1) := by
  exact theorem2_worst_parallel_asymptotic q hqn hγ

/-- Theorem 2. Typical errors under uniform and worst inputs. -/
theorem typical_parallel (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => binomialTail n (q n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n => uniformProbability (fun w : Cube n → Bool =>
      δ < |parallelAverageError n (q n) w/(binomialTail n (q n)/2)-1| ∨
        δ < |parallelError n (q n) w/(binomialTail n (q n)/2)-1|)) atTop (𝓝 0) := by
  exact theorem2_almost_all_parallel_asymptotic q hqn hγ δ hδ

/-- Theorem 3. Attained dual maximum and both finite bounds. -/
theorem sos_duality (n q : ℕ) :
    ∃ l∈normalizedSOSDual (LinearMap.range (cutoffMatrix n q).mulVecLin),
      worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin)=negativeMass l ∧
      (∀ a∈normalizedSOSDual (LinearMap.range (cutoffMatrix n q).mulVecLin),
        negativeMass a≤negativeMass l) ∧
      (missingFraction n q)^2/32≤
        worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin) ∧
      worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin)≤
        min (1/2) ((missingFraction n q)^2/
          ((missingFraction n q)^2+(1-missingFraction n q)^2)) := by
  exact quantum_theorem_three n q

/-- Almost all functions require every bit for exact parallel computation. -/
theorem exact_parallel :
    Tendsto (fun n => uniformProbability (fun f : Cube n → Bool =>
      ∃ q < n, parallelError n q f ≤ 0)) atTop (𝓝 0) := by
  exact random_exact_parallel_requires_all

/-- Both level sets admit exact sums of squares at the stated budget with high probability. -/
theorem typical_sos :
    Tendsto (fun n => uniformProbability (fun f : Cube n → Bool =>
      ¬exactSOSPair (cutoffMatrix n (randomSOSBudget n)) f)) atTop (𝓝 0) := by
  exact random_exactSOS_probability_tendsto

/-- Universal algorithms have the same leading error as parallel algorithms. -/
theorem universal_limit (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop, q n < n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => universalError n (q n)/(missingFraction n (q n)/2)) atTop (𝓝 1) := by
  exact universalError_ratio_tendsto q hq hg

/-- The missing fraction of Walsh characters is the binomial tail. -/
theorem tail_identity (n q : ℕ) :
    missingFraction n q=binomialTail n q := by
  exact missingFraction_eq_binomialTail n q

/-- Near-maximal parallel error is compatible with exact adaptive computation at a sublinear budget. -/
theorem separation (q : ℕ → ℕ) (hq : ∀ᶠ n in atTop, q n < n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    ∃ (f : (n : ℕ) → Cube n → Bool) (r : ℕ → ℕ),
      Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 ∈ quantumFeasibleErrors n (r n) (f n)) ∧
      Tendsto (fun n => parallelAverageError n (q n) (f n)/(missingFraction n (q n)/2))
        atTop (𝓝 1) ∧
      Tendsto (fun n => parallelError n (q n) (f n)/(missingFraction n (q n)/2))
        atTop (𝓝 1) := by
  obtain ⟨v,f,_,ht,he⟩ := addressed_family_exists q hq hg
  refine ⟨f,fun n => addressedAddressBits n + addressedQueryCap n (q n),
    addressed_queryCost_ratio_tendsto q hq hg, ?_, ht⟩
  filter_upwards [he] with n hn
  exact exact_readout _ hn.2.2.1

end Quantum
