module

public import AiMath.QuantumAddressedCoordinates
public import AiMath.QuantumAGZReadoutPhysical

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

noncomputable def parityOutput {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : Bool :=
  decide (walsh S x < 0)

/-- Read just the selected input coordinates, then compute their parity. -/
theorem parityOutput_readout {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    ReadoutComputableInMod 2 (parityOutput S) S.card := by
  by_cases hs : S.card = 0
  · have he : S=∅ := Finset.card_eq_zero.mp hs
    subst S
    have he : parityOutput (∅ : Finset (Fin n)) = fun _ => false := by
      funext x
      simp [parityOutput]
    rw [he]
    exact readoutComputableInMod_const false
  · let : NeZero S.card := ⟨hs⟩
    let e : Fin S.card ≃ S := S.equivFin.symm
    let emb : Fin S.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
    let g : Cube S.card → Bool := parityOutput Finset.univ
    have h := (readoutComputableInMod_full g).subinstance emb
    have he (x : Cube n) : g (x ∘ emb) = parityOutput S x := by
      unfold parityOutput
      have hh := e.prod_comp (fun j : S => bitSign (x j))
      simp only [g,parityOutput,walsh,Finset.mem_univ,ite_true] at *
      congr 2
      calc
        (∏ i : Fin S.card, bitSign (x (emb i))) = ∏ j : S, bitSign (x j) := by
          exact hh
        _ = ∏ i : Fin n, if i ∈ S then bitSign (x i) else 1 := by
          rw [← Finset.prod_filter]
          simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_coe_sort_eq_attach]
          exact Finset.prod_attach S (fun j => bitSign (x j))
    simpa only [he] using h

/-- Reading address bits then the chosen parity is an exact physical
algorithm; all address branches fit the common data-query cap r. -/
theorem addressed_readout {m k r : ℕ} (hm : 0 < m)
    (table : Cube m → Finset (Fin k)) (hr : ∀ a, (table a).card ≤ r) :
    ReadoutComputableInMod 2 (addressedFunction table) (m+r) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (m+k) := ⟨by omega⟩
  let addr : Cube (m+k) → Cube m := fun x i => x (Fin.castAdd k i)
  let left : Fin m ↪ Fin (m+k) := ⟨Fin.castAdd k,Fin.castAdd_injective _ _⟩
  have haddr : ReadoutComputableInMod 2 addr m :=
    (readoutComputableInMod_full (id : Cube m → Cube m)).subinstance left
  let sel : Cube m → Finset (Fin (m+k)) := fun a => (table a).map
    ⟨Fin.natAdd m,Fin.natAdd_injective _ _⟩
  have hdata (a : Cube m) : ReadoutComputableInMod 2 (parityOutput (sel a)) r := by
    exact (parityOutput_readout (sel a)).pad (by simpa [sel] using hr a)
  have h := haddr.bind hdata
  have he (x : Cube (m+k)) : parityOutput (sel (addr x)) x = addressedFunction table x := by
    unfold parityOutput addressedFunction addressedSign
    congr 1
    congr 1
    unfold walsh sel
    rw [← Finset.prod_filter,← Finset.prod_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_map]
    rfl
  simpa only [he] using h

theorem addressed_quantumError_eq_zero {m k r : ℕ} (hm : 0 < m)
    (table : Cube m → Finset (Fin k)) (hr : ∀ a, (table a).card ≤ r) :
    quantumError (m+k) (m+r) (addressedFunction table) = 0 :=
  readoutComputableInMod2_quantumError_eq_zero _ (addressed_readout hm table hr)

#print axioms addressed_quantumError_eq_zero
end AiMath.Quantum
