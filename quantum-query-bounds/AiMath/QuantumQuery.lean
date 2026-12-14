module

public import AiMath.QuantumCube

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff

/-- The complex Fourier cutoff space in counting measure. -/
def fourierSpace (n q : ℕ) : Submodule ℂ (Cube n → ℂ) :=
  Submodule.span ℂ {f | ∃ S : Finset (Fin n), S.card ≤ q ∧
    f = fun x => (walsh S x : ℂ)}

 theorem character_mem_fourierSpace {n q : ℕ} (S : Finset (Fin n)) (h : S.card ≤ q) :
    (fun x => (walsh S x : ℂ)) ∈ fourierSpace n q :=
  Submodule.subset_span ⟨S, h, rfl⟩

 theorem fourierSpace_mono {n q r : ℕ} (h : q ≤ r) :
    fourierSpace n q ≤ fourierSpace n r := by
  apply Submodule.span_le.mpr
  rintro f ⟨S, hS, rfl⟩
  exact character_mem_fourierSpace S (hS.trans h)

 theorem constant_mem_fourierSpace (n q : ℕ) (c : ℂ) :
    (fun _ : Cube n => c) ∈ fourierSpace n q := by
  have h := (fourierSpace n q).smul_mem c
    (character_mem_fourierSpace (n := n) (q := q) ∅ (by simp))
  have he : c • (fun x : Cube n => (walsh ∅ x : ℂ)) = (fun _ : Cube n => c) := by
    ext x; simp
  rwa [he] at h

/-- Multiplication by a single coordinate phase is a fixed linear map. -/
def coordinateMultiplier {n : ℕ} (i : Fin n) :
    (Cube n → ℂ) →ₗ[ℂ] (Cube n → ℂ) where
  toFun f x := (bitSign (x i) : ℂ) * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

 theorem coordinateMultiplier_character {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    coordinateMultiplier i (fun x => (walsh S x : ℂ)) =
      fun x => (walsh (S ∆ {i}) x : ℂ) := by
  ext x
  simp [coordinateMultiplier, walsh_mul, mul_comm]

/-- One oracle use increases Fourier degree by at most one. -/
theorem coordinateMultiplier_mem {n q : ℕ} (i : Fin n) {f : Cube n → ℂ}
    (hf : f ∈ fourierSpace n q) :
    coordinateMultiplier i f ∈ fourierSpace n (q+1) := by
  suffices hh : fourierSpace n q ≤
      (fourierSpace n (q+1)).comap (coordinateMultiplier i) from hh hf
  apply Submodule.span_le.mpr
  rintro f ⟨S, hS, rfl⟩
  change coordinateMultiplier i (fun x => (walsh S x : ℂ)) ∈ fourierSpace n (q+1)
  rw [coordinateMultiplier_character]
  apply character_mem_fourierSpace
  calc
    (S ∆ {i}).card ≤ (S ∪ {i}).card := Finset.card_le_card Finset.symmDiff_subset_union
    _ ≤ S.card + ({i} : Finset (Fin n)).card := Finset.card_union_le S {i}
    _ ≤ q+1 := by simpa using Nat.add_le_add_right hS 1

/-- Each final amplitude belongs to the Fourier cutoff space. -/
def LowDegreeState {n : ℕ} {κ : Type*} (q : ℕ) (ψ : Cube n → κ → ℂ) : Prop :=
  ∀ j, (fun x => ψ x j) ∈ fourierSpace n q

/-- An arbitrary input-independent linear transformation of the workspace. -/
def mixState {n : ℕ} {κ : Type*} [Fintype κ]
    (U : κ → κ → ℂ) (ψ : Cube n → κ → ℂ) : Cube n → κ → ℂ :=
  fun x j => ∑ k, U j k * ψ x k

/-- A phase query with an explicitly inactive option at each workspace basis vector. -/
def queryState {n : ℕ} {κ : Type*}
    (index : κ → Option (Fin n)) (ψ : Cube n → κ → ℂ) : Cube n → κ → ℂ :=
  fun x j => match index j with
    | none => ψ x j
    | some i => (bitSign (x i) : ℂ) * ψ x j

 theorem lowDegree_mix {n q : ℕ} {κ : Type*} [Fintype κ]
    (U : κ → κ → ℂ) {ψ : Cube n → κ → ℂ} (hψ : LowDegreeState q ψ) :
    LowDegreeState q (mixState U ψ) := by
  intro j
  have hh := Submodule.sum_mem (fourierSpace n q)
    (fun k (_ : k ∈ Finset.univ) => (fourierSpace n q).smul_mem (U j k) (hψ k))
  have he : (∑ k, U j k • (fun x => ψ x k)) = (fun x => mixState U ψ x j) := by
    ext x; simp [mixState]
  rwa [he] at hh

 theorem lowDegree_query {n q : ℕ} {κ : Type*}
    (index : κ → Option (Fin n)) {ψ : Cube n → κ → ℂ} (hψ : LowDegreeState q ψ) :
    LowDegreeState (q+1) (queryState index ψ) := by
  intro j
  cases h : index j with
  | none =>
    simpa [queryState, h] using fourierSpace_mono (Nat.le_succ q) (hψ j)
  | some i =>
    simpa [queryState, h, coordinateMultiplier] using coordinateMultiplier_mem i (hψ j)

/-- Phase-oracle circuits with arbitrary input-independent linear maps. Unitarity
is deliberately not required: the degree bound holds on this larger class. -/
inductive PhaseCircuit (n : ℕ) (κ : Type*) [Fintype κ] :
    ℕ → (Cube n → κ → ℂ) → Prop
  | initial (v : κ → ℂ) : PhaseCircuit n κ 0 (fun _ => v)
  | mix {q : ℕ} {ψ : Cube n → κ → ℂ} (U : κ → κ → ℂ)
      (h : PhaseCircuit n κ q ψ) : PhaseCircuit n κ q (mixState U ψ)
  | query {q : ℕ} {ψ : Cube n → κ → ℂ} (index : κ → Option (Fin n))
      (h : PhaseCircuit n κ q ψ) : PhaseCircuit n κ (q+1) (queryState index ψ)

/-- The degree theorem is derived by induction on the actual oracle circuit. -/
theorem PhaseCircuit.lowDegree {n q : ℕ} {κ : Type*} [Fintype κ]
    {ψ : Cube n → κ → ℂ} (h : PhaseCircuit n κ q ψ) : LowDegreeState q ψ := by
  induction h with
  | initial v => exact fun j => constant_mem_fourierSpace n 0 (v j)
  | mix U h ih => exact lowDegree_mix U ih
  | query index h ih => exact lowDegree_query index ih

/-- Accepting probability after a fixed linear measurement operator, expressed
as the sum of squared moduli of its amplitudes. -/
def acceptance {n : ℕ} {κ : Type*} [Fintype κ]
    (W : κ → κ → ℂ) (ψ : Cube n → κ → ℂ) (x : Cube n) : ℝ :=
  ∑ j, Complex.normSq (mixState W ψ x j)

/-- The paper's low-degree sum-of-squares representation, with no amplitude
representation assumed as a theorem hypothesis. -/
theorem PhaseCircuit.acceptance_sos {n q : ℕ} {κ : Type*} [Fintype κ]
    {ψ : Cube n → κ → ℂ} (h : PhaseCircuit n κ q ψ) (W : κ → κ → ℂ) :
    ∃ a : κ → Cube n → ℂ,
      (∀ j, a j ∈ fourierSpace n q) ∧
      ∀ x, acceptance W ψ x = ∑ j, Complex.normSq (a j x) := by
  refine ⟨fun j x => mixState W ψ x j, lowDegree_mix W h.lowDegree, ?_⟩
  intro x
  rfl

#print axioms PhaseCircuit.lowDegree
#print axioms PhaseCircuit.acceptance_sos
end AiMath.Quantum
