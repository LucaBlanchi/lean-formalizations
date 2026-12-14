module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# Worst-case quantum query complexity at small error

All probabilities are finite counting probabilities. The circuit models have
arbitrary finite ancillas. A missing index acts as the identity. Both outcomes
of a binary measurement have explicit Kraus operators.
-/

namespace OdlyzkoPoonen
-- Finite counting conventions from Kogler's 0BSD library (see vendor).
noncomputable def uniformProbability {α : Type*} [Fintype α] (E : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / Fintype.card α

def trueBitCount {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i ↦ w i = true)).card

end OdlyzkoPoonen

namespace AiMath.Quantum
open scoped BigOperators symmDiff
open Matrix OdlyzkoPoonen

/-! Adaptive circuits. The query count is the index of the inductive predicate. -/
abbrev Cube (n : ℕ) := Fin n → Bool

abbrev QueryWorkspace (n m : ℕ) := Fin m × (Option (Fin n) × Bool)

def mixState {n : ℕ} {κ : Type*} [Fintype κ]
    (U : κ → κ → ℂ) (ψ : Cube n → κ → ℂ) : Cube n → κ → ℂ :=
  fun x j => ∑ k, U j k * ψ x k

def bitQueryState {n : ℕ} {κ : Type*}
    (index : κ → Option (Fin n)) (flip : κ → κ)
    (ψ : Cube n → κ → ℂ) : Cube n → κ → ℂ :=
  fun x j => match index j with
    | none => ψ x j
    | some i => if x i then ψ x (flip j) else ψ x j

def canonicalIndex {n m : ℕ} (j : QueryWorkspace n m) : Option (Fin n) := j.2.1

def canonicalFlip {n m : ℕ} (j : QueryWorkspace n m) : QueryWorkspace n m :=
  (j.1,j.2.1,!j.2.2)

inductive PhysicalBitCircuit (n m : ℕ) :
    ℕ → (Cube n → QueryWorkspace n m → ℂ) → Prop
  | initial (v : QueryWorkspace n m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1) :
      PhysicalBitCircuit n m 0 (fun _ => v)
  | mix {q : ℕ} {ψ : Cube n → QueryWorkspace n m → ℂ}
      (U : Matrix (QueryWorkspace n m) (QueryWorkspace n m) ℂ) (hU : Uᴴ*U=1)
      (h : PhysicalBitCircuit n m q ψ) : PhysicalBitCircuit n m q (mixState U ψ)
  | query {q : ℕ} {ψ : Cube n → QueryWorkspace n m → ℂ}
      (h : PhysicalBitCircuit n m q ψ) :
      PhysicalBitCircuit n m (q+1) (bitQueryState canonicalIndex canonicalFlip ψ)

structure BinaryInstrument (κ : Type*) [Fintype κ] [DecidableEq κ] where
  zero : Matrix κ κ ℂ
  one : Matrix κ κ ℂ
  complete : zeroᴴ*zero + oneᴴ*one = 1

def acceptance {n : ℕ} {κ : Type*} [Fintype κ]
    (W : κ → κ → ℂ) (ψ : Cube n → κ → ℂ) (x : Cube n) : ℝ :=
  ∑ j, Complex.normSq (mixState W ψ x j)

def quantumFeasibleErrors (n q : ℕ) (f : Cube n → Bool) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ (m r : ℕ) (_hm : 0 < m) (_hr : r ≤ q)
      (ψ : Cube n → QueryWorkspace n m → ℂ)
      (_hψ : PhysicalBitCircuit n m r ψ)
      (G : BinaryInstrument (QueryWorkspace n m)),
        ∀ x, (if f x then acceptance G.zero ψ x else acceptance G.one ψ x) ≤ e}

noncomputable def quantumError (n q : ℕ) (f : Cube n → Bool) : ℝ :=
  sInf (quantumFeasibleErrors n q f)

noncomputable def worstQuantumError (n q : ℕ) : ℝ :=
  sSup (Set.range (quantumError n q))

noncomputable def quantumThreshold (n : ℕ) (ε : ℝ) : ℕ :=
  sInf {q : ℕ | worstQuantumError n q ≤ ε}

/-! Parallel circuits. The error profiles below select the bit oracle (phase = false). -/
abbrev BatchControl (n q m : ℕ) := Fin m × (Fin q → Option (Fin n))

abbrev BatchWorkspace (n q m : ℕ) := Cube q × BatchControl n q m

def bitSign (b : Bool) : ℝ := if b then -1 else 1

def walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i, if i ∈ S then bitSign (x i) else 1

def optionFrequency {n : ℕ} (i : Option (Fin n)) : Finset (Fin n) :=
  Option.casesOn (motive := fun _ => Finset (Fin n)) i ∅ (fun j => {j})

def parityFrequency {n : ℕ} : List (Option (Fin n)) → Finset (Fin n)
  | [] => ∅
  | i::l => optionFrequency i ∆ parityFrequency l

def activeBatchIndex {n q : ℕ} (index : Fin q → Option (Fin n)) (answer : Cube q)
    (r : Fin q) : Option (Fin n) := if answer r then index r else none

def batchFrequency {n q : ℕ} (index : Fin q → Option (Fin n)) (answer : Cube q) : Finset (Fin n) :=
  parityFrequency (List.ofFn (activeBatchIndex index answer))

noncomputable def batchPhaseOracle (n q m : ℕ) (x : Cube n) :
    Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ :=
  Matrix.diagonal (fun j => (walsh (batchFrequency j.2.2 j.1) x : ℂ))

def cubeTranslate {n : ℕ} (z x : Cube n) : Cube n := fun j => xor (x j) (z j)

def cubeTranslationEquiv {q : ℕ} (z : Cube q) : Equiv.Perm (Cube q) :=
  Function.Involutive.toPerm (cubeTranslate z) (by
    intro b
    funext r
    cases hb : b r <;> cases hz : z r <;> simp [cubeTranslate,hb,hz])

noncomputable def answerTranslation {q : ℕ} (z : Cube q) : Matrix (Cube q) (Cube q) ℂ :=
  (cubeTranslationEquiv z).permMatrix ℂ

def queriedAnswerWord {n q : ℕ} (index : Fin q → Option (Fin n)) (x : Cube n) : Cube q :=
  fun r => Option.casesOn (motive := fun _ => Bool) (index r) false x

noncomputable def batchBitOracle (n q m : ℕ) (x : Cube n) :
    Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ :=
  Matrix.blockDiagonal (fun c : BatchControl n q m => answerTranslation (queriedAnswerWord c.2 x))

noncomputable def batchOracleFor (phase : Bool) (n q m : ℕ) (x : Cube n) :
    Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ :=
  if phase then batchPhaseOracle n q m x else batchBitOracle n q m x

noncomputable def batchOutputMass (phase : Bool) {n q m : ℕ}
    (W : Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ)
    (v : BatchWorkspace n q m → ℂ) (x : Cube n) : ℝ :=
  ∑ j,Complex.normSq ((W *ᵥ (batchOracleFor phase n q m x *ᵥ v)) j)

noncomputable def batchWrongProbability (phase : Bool) {n q m : ℕ}
    (f : Cube n → Bool) (G : BinaryInstrument (BatchWorkspace n q m))
    (v : BatchWorkspace n q m → ℂ) (x : Cube n) : ℝ :=
  if f x then batchOutputMass phase G.zero v x else batchOutputMass phase G.one v x

def parallelFeasibleErrors (phase : Bool) (n q : ℕ) (f : Cube n → Bool) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ (m : ℕ) (_hm : 0<m) (v : BatchWorkspace n q m → ℂ)
      (_hv : (∑ j,Complex.normSq (v j))=1) (G : BinaryInstrument (BatchWorkspace n q m)),
        ∀ x,batchWrongProbability phase f G v x ≤ e}

noncomputable def parallelError (n q : ℕ) (f : Cube n → Bool) : ℝ :=
  sInf (parallelFeasibleErrors false n q f)

noncomputable def worstParallelError (n q : ℕ) : ℝ :=
  sSup (Set.range (parallelError n q))

noncomputable def binomialTail (n q : ℕ) : ℝ :=
  uniformProbability (fun w : Fin n → Bool => q<trueBitCount w)

def parallelAverageFeasibleErrors (phase : Bool) (n q : ℕ) (f : Cube n → Bool) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ (m : ℕ) (_hm : 0<m) (v : BatchWorkspace n q m → ℂ)
      (_hv : (∑ j,Complex.normSq (v j))=1) (G : BinaryInstrument (BatchWorkspace n q m)),
        (2:ℝ)^(-(n:ℤ))*(∑ x,batchWrongProbability phase f G v x) ≤ e}

noncomputable def parallelAverageError (n q : ℕ) (f : Cube n → Bool) : ℝ :=
  sInf (parallelAverageFeasibleErrors false n q f)

/-! The cone consists of finite sums of pointwise squares of real vectors in V. -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def isSOS (V : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → (ι → ℝ)), (∀ j, v j ∈ V) ∧
    ∀ i, p i = ∑ j, (v j i)^2

noncomputable def pairing (l p : ι → ℝ) : ℝ := ∑ i, l i * p i

noncomputable def absoluteMass (l : ι → ℝ) : ℝ := ∑ i, |l i|

def normalizedSOSDual (V : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ) :=
  {l | (∀ p, isSOS V p → 0 ≤ pairing l p) ∧ absoluteMass l=1}

/-! Orthogonal projection onto the span of Walsh characters of degree at most q. -/
def cutoff (n q : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => S.card ≤ q)

-- The original modules separately generate the witness that 2 ≥ 2 for
-- real numerals. Give each witness its own name here too, since the
-- single-file elaborator otherwise shares them across definitions.
lemma cutoffKernel._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

noncomputable def cutoffKernel (n q : ℕ) (x y : Cube n) : ℝ :=
  ((@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ cutoffKernel._proof_1))^n)⁻¹ * ∑ S ∈ cutoff n q, walsh S x * walsh S y

noncomputable def cutoffMatrix (n q : ℕ) : Matrix (Cube n) (Cube n) ℝ :=
  cutoffKernel n q

def sosFeasibleErrors (V : Submodule ℝ (ι → ℝ)) (f : ι → Bool) : Set ℝ :=
  {e | ∃ p,isSOS V p ∧ isSOS V (fun i => 1-p i) ∧
    ∀ i,|p i-(if f i then 1 else 0)|≤e}

noncomputable def sosError (V : Submodule ℝ (ι → ℝ)) (f : ι → Bool) : ℝ :=
  sInf (sosFeasibleErrors V f)

noncomputable def worstSOSError (V : Submodule ℝ (ι → ℝ)) : ℝ :=
  sSup (Set.range (sosError V))

noncomputable def negativeMass (l : ι → ℝ) : ℝ := ∑ i, max 0 (-l i)

abbrev MissingFourier (n q : ℕ) := {S : Finset (Fin n) // S ∉ cutoff n q}

lemma missingFraction._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

noncomputable def missingFraction (n q : ℕ) : ℝ :=
  (Fintype.card (MissingFourier n q) : ℝ)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ missingFraction._proof_1))^n

def exactSOSPair {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (f : ι → Bool) : Prop :=
  isSOS (LinearMap.range P.mulVecLin) (fun i => if f i then 1 else 0) ∧
  isSOS (LinearMap.range P.mulVecLin) (fun i => if f i then 0 else 1)

/-! Explicit integer budget for the random-function upper bound. -/
lemma randomSOSBudget._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

noncomputable def randomSOSBudget (n : ℕ) : ℕ :=
  ⌈(n:ℝ)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ randomSOSBudget._proof_1)) + Real.sqrt ((n:ℝ)*Real.log (100*n)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ randomSOSBudget._proof_1)))⌉₊

/-! A single prepared state must work for all functions. Only the measurement may vary. -/
def universalFeasibleErrors (n q : ℕ) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ (m r : ℕ), 0 < m ∧ r ≤ q ∧
    ∃ ψ : Cube n → QueryWorkspace n m → ℂ, PhysicalBitCircuit n m r ψ ∧
      ∀ f : Cube n → Bool, ∃ G : BinaryInstrument (QueryWorkspace n m),
        ∀ x, (if f x then acceptance G.zero ψ x else acceptance G.one ψ x) ≤ e}

noncomputable def universalError (n q : ℕ) := sInf (universalFeasibleErrors n q)

end AiMath.Quantum

open AiMath.Quantum OdlyzkoPoonen Filter Topology
namespace Quantum

/-- Theorem 1. Uniformity includes arbitrarily small positive error. -/
theorem uniform_threshold {ε₀ : ℝ} (hε₀pos : 0<ε₀) (hε₀ : ε₀<1/10) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0<ε → ε≤ε₀ →
      (n:ℝ)/2+a*min (n:ℝ) (Real.sqrt ((n:ℝ)*Real.log (1/ε)))≤
          (quantumThreshold n ε:ℝ) ∧
      (quantumThreshold n ε:ℝ)≤
        (n:ℝ)/2+2*min (n:ℝ) (Real.sqrt ((n:ℝ)*Real.log (1/ε))) := by
  sorry

/-- Theorem 2. Finite upper bound for simultaneous queries. -/
theorem parallel_upper (n q : ℕ) :
    worstParallelError n q≤min (1/2:ℝ) (binomialTail n q/(2*(1-binomialTail n q))) := by
  sorry

/-- Theorem 2. Worst-function parallel asymptotic. -/
theorem parallel_limit (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => binomialTail n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => worstParallelError n (q n)/(binomialTail n (q n)/2)) atTop (𝓝 1) := by
  sorry

/-- Theorem 2. Typical errors under uniform and worst inputs. -/
theorem typical_parallel (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => binomialTail n (q n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n => uniformProbability (fun w : Cube n → Bool =>
      δ < |parallelAverageError n (q n) w/(binomialTail n (q n)/2)-1| ∨
        δ < |parallelError n (q n) w/(binomialTail n (q n)/2)-1|)) atTop (𝓝 0) := by
  sorry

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
  sorry

/-- Almost all functions require every bit for exact parallel computation. -/
theorem exact_parallel :
    Tendsto (fun n => uniformProbability (fun f : Cube n → Bool =>
      ∃ q < n, parallelError n q f ≤ 0)) atTop (𝓝 0) := by
  sorry

/-- Both level sets admit exact sums of squares at the stated budget with high probability. -/
theorem typical_sos :
    Tendsto (fun n => uniformProbability (fun f : Cube n → Bool =>
      ¬exactSOSPair (cutoffMatrix n (randomSOSBudget n)) f)) atTop (𝓝 0) := by
  sorry

/-- Universal algorithms have the same leading error as parallel algorithms. -/
theorem universal_limit (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop, q n < n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => universalError n (q n)/(missingFraction n (q n)/2)) atTop (𝓝 1) := by
  sorry

/-- The missing fraction of Walsh characters is the binomial tail. -/
theorem tail_identity (n q : ℕ) :
    missingFraction n q=binomialTail n q := by
  sorry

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
  sorry

end Quantum
