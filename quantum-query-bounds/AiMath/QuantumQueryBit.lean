module

public import AiMath.QuantumQuery

@[expose] public section

namespace AiMath.Quantum

/-- Computational-basis bit oracle. In a physical workspace, `flip` toggles
only the answer bit and `index` reads the index register. The degree theorem
holds even without requiring those extra structural properties. -/
def bitQueryState {n : ℕ} {κ : Type*}
    (index : κ → Option (Fin n)) (flip : κ → κ)
    (ψ : Cube n → κ → ℂ) : Cube n → κ → ℂ :=
  fun x j => match index j with
    | none => ψ x j
    | some i => if x i then ψ x (flip j) else ψ x j

/-- A bit-oracle output amplitude is a sum of a degree-q term and one
coordinate phase times a degree-q term. -/
theorem lowDegree_bitQuery {n q : ℕ} {κ : Type*}
    (index : κ → Option (Fin n)) (flip : κ → κ)
    {ψ : Cube n → κ → ℂ} (hψ : LowDegreeState q ψ) :
    LowDegreeState (q+1) (bitQueryState index flip ψ) := by
  intro j
  cases hj : index j with
  | none => simpa [bitQueryState,hj] using fourierSpace_mono (Nat.le_succ q) (hψ j)
  | some i =>
    let a : Cube n → ℂ := (1/2 : ℂ) • ((fun x => ψ x j)+(fun x => ψ x (flip j)))
    let b : Cube n → ℂ := (1/2 : ℂ) • ((fun x => ψ x j)-(fun x => ψ x (flip j)))
    have ha : a ∈ fourierSpace n q :=
      (fourierSpace n q).smul_mem _ ((fourierSpace n q).add_mem (hψ j) (hψ (flip j)))
    have hb : b ∈ fourierSpace n q :=
      (fourierSpace n q).smul_mem _ ((fourierSpace n q).sub_mem (hψ j) (hψ (flip j)))
    have hc := (fourierSpace n (q+1)).add_mem
      (fourierSpace_mono (Nat.le_succ q) ha) (coordinateMultiplier_mem i hb)
    have he : a + coordinateMultiplier i b = (fun x => bitQueryState index flip ψ x j) := by
      ext x
      cases hx : x i <;> simp [a,b,coordinateMultiplier,bitQueryState,hj,hx,bitSign] <;> ring
    rwa [he] at hc

/-- Explicit bit-oracle circuit. Fixed linear maps include every unitary
interleaving; no input-dependent non-oracle operation is permitted. -/
inductive BitCircuit (n : ℕ) (κ : Type*) [Fintype κ] :
    ℕ → (Cube n → κ → ℂ) → Prop
  | initial (v : κ → ℂ) : BitCircuit n κ 0 (fun _ => v)
  | mix {q : ℕ} {ψ : Cube n → κ → ℂ} (U : κ → κ → ℂ)
      (h : BitCircuit n κ q ψ) : BitCircuit n κ q (mixState U ψ)
  | query {q : ℕ} {ψ : Cube n → κ → ℂ} (index : κ → Option (Fin n))
      (flip : κ → κ) (h : BitCircuit n κ q ψ) :
      BitCircuit n κ (q+1) (bitQueryState index flip ψ)

theorem BitCircuit.lowDegree {n q : ℕ} {κ : Type*} [Fintype κ]
    {ψ : Cube n → κ → ℂ} (h : BitCircuit n κ q ψ) : LowDegreeState q ψ := by
  induction h with
  | initial v => exact fun j => constant_mem_fourierSpace n 0 (v j)
  | mix U h ih => exact lowDegree_mix U ih
  | query index flip h ih => exact lowDegree_bitQuery index flip ih

/-- The low-degree SOS conclusion for the computational-basis bit oracle. -/
theorem BitCircuit.acceptance_sos {n q : ℕ} {κ : Type*} [Fintype κ]
    {ψ : Cube n → κ → ℂ} (h : BitCircuit n κ q ψ) (W : κ → κ → ℂ) :
    ∃ a : κ → Cube n → ℂ,
      (∀ j, a j ∈ fourierSpace n q) ∧
      ∀ x, acceptance W ψ x = ∑ j, Complex.normSq (a j x) := by
  refine ⟨fun j x => mixState W ψ x j, lowDegree_mix W h.lowDegree, ?_⟩
  intro x
  rfl

#print axioms BitCircuit.lowDegree
#print axioms BitCircuit.acceptance_sos
end AiMath.Quantum
